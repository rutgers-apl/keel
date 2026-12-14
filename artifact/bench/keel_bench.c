/*
 * User-space benchmark driver for the printed checker (Vbcf/c/vbcf.c), the
 * counterpart of `bcf-checker -b` in BCF's repository: it times only the
 * call of the checker (CLOCK_MONOTONIC) and prints the same JSON line,
 *   {"time_us": T, "memory_bytes": M, "status": S}
 * With -DKEEL_MEM_PROFILE, M is the peak of bytes held by the checker's
 * allocations, counted with malloc_usable_size as BCF's lib/slab.c does under
 * BCF_MEM_PROFILE; without it, M is 0 and the allocator is untouched.
 * usage: keel_bench -b <file.bcf>
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef KEEL_MEM_PROFILE
#include <malloc.h>
static long mem_now, mem_max;
static void mem_add(void *p, long sign)
{
	if (!p)
		return;
	mem_now += sign * (long)malloc_usable_size(p);
	if (mem_now > mem_max)
		mem_max = mem_now;
}
static void *bench_calloc(size_t n, size_t size)
{
	void *p = calloc(n, size);

	mem_add(p, 1);
	return p;
}
static void *bench_realloc(void *old, size_t size)
{
	void *p;

	if (old)
		mem_add(old, -1);
	p = realloc(old, size);
	mem_add(p ? p : old, 1);
	return p;
}
static void bench_free(void *p)
{
	mem_add(p, -1);
	free(p);
}
#define calloc bench_calloc
#define realloc bench_realloc
#define free bench_free
#endif

#include "embc_user.h"

unsigned long embc_alloc_count;
long embc_live_blocks;

int embc_alloc_fails(unsigned long k)
{
	(void)k;
	return 0;
}

#include "vbcf.c"

#ifdef KEEL_MEM_PROFILE
#undef calloc
#undef realloc
#undef free
#endif

static u32 *read_file(const char *path, long *size)
{
	FILE *f = fopen(path, "rb");
	u32 *words;

	if (!f)
		return NULL;
	fseek(f, 0, SEEK_END);
	*size = ftell(f);
	fseek(f, 0, SEEK_SET);
	words = malloc((size_t)*size + 4);
	if (!words || fread(words, 1, (size_t)*size, f) != (size_t)*size)
		return NULL;
	fclose(f);
	return words;
}

int main(int argc, char **argv)
{
	struct timespec start, end;
	unsigned long time_us;
	long size, mem = 0;
	u32 *words;
	u32 r;

	if (argc != 3 || strcmp(argv[1], "-b") != 0) {
		fprintf(stderr, "usage: keel_bench -b <file.bcf>\n");
		return 2;
	}
	words = read_file(argv[2], &size);
	if (!words)
		return 2;
	clock_gettime(CLOCK_MONOTONIC, &start);
	r = vbcf_check_proof(NULL, 0, (bpfptr_t){ words }, (u32)size);
	clock_gettime(CLOCK_MONOTONIC, &end);
#ifdef KEEL_MEM_PROFILE
	mem = mem_max;
#endif
	time_us = (unsigned long)(end.tv_sec - start.tv_sec) * 1000000UL +
		  (unsigned long)(end.tv_nsec - start.tv_nsec) / 1000;
	printf("{\"time_us\": %lu, \"memory_bytes\": %ld, \"status\": %d}\n",
	       time_us, mem, r == 0 ? 0 : (int)r);
	free(words);
	return 0;
}
