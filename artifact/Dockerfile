# Keel artifact image.  Build from the repository root:
#   docker build -f artifact/Dockerfile -t keel-artifact .
# Contents: Lean 4.34 with Keel built (proofs included), BCF's checker and
# certificate corpus at a pinned commit, and the benchmark drivers.
FROM ubuntu:24.04

ARG DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
        build-essential ca-certificates curl git python3 time \
    && rm -rf /var/lib/apt/lists/*

# Lean, through elan; the toolchain itself comes from lean-toolchain below.
ENV ELAN_HOME=/opt/elan PATH=/opt/elan/bin:$PATH
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
        | sh -s -- -y --no-modify-path --default-toolchain none

# BCF's repository at the commit the paper used: its checker, its corpus of
# 1,891 certificates and its benchmark script (GPL-2.0, see /opt/bcf/LICENSE).
ARG BCF_COMMIT=821ecc14809648cbf0a7866668bb0f776d77e779
RUN git init -q /opt/bcf && cd /opt/bcf \
    && git remote add origin https://github.com/SunHao-0/BCF.git \
    && git config core.sparseCheckout true \
    && printf '/bcf-checker/\n/bcf-proofs/\n/scripts/\n/LICENSE\n/README.md\n' > .git/info/sparse-checkout \
    && git fetch -q --depth 1 --filter=blob:none origin $BCF_COMMIT \
    && git checkout -q FETCH_HEAD \
    && ls bcf-proofs | wc -l

# Keel.  The Lean dependency (the Clight model) is fetched by lake here, at the
# revision pinned in lake-manifest.json.  The Lean sources come first and
# everything else after them, so that changing a script, the kernel files
# or a README does not rebuild the proofs.
WORKDIR /opt/keel
COPY lean-toolchain lakefile.toml lake-manifest.json LICENSE README.md ./
COPY Bcf.lean BcfMain.lean EmbC.lean Vbcf.lean ./
COPY Bcf Bcf
COPY EmbC EmbC
COPY Vbcf Vbcf
COPY tools tools
RUN rm -f Vbcf/c/vbcf_c Vbcf/c/trace_test \
    && lake build \
    && lake build Vbcf.Proof.ClightFinal Vbcf.Proof.CostFinal vbcf bcfcheck
# Files no Lean build reads come after it.
COPY tests tests
COPY kernel kernel
COPY artifact artifact
RUN sh artifact/scripts/build_tools.sh

ENV KEEL=/opt/keel BCF=/opt/bcf BIN=/opt/bin OUT=/results
CMD ["bash"]
