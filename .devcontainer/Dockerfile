FROM mcr.microsoft.com/devcontainers/base:ubuntu-24.04

# A UTF-8 locale: the Stainless jar contains a class file with a non-ASCII name, and with
# the image's default POSIX locale the JVM cannot map it, so Stainless dies before extraction
# (`InvalidPathException ... shapeless/$tilde$qmark$greater$?.class`).
ENV LANG=C.UTF-8 LC_ALL=C.UTF-8

# clang for native/build.sh (the GenC output uses C99 VLAs — same reason the
# Windows build uses ClangCL); Python 3.12 (Ubuntu 24.04's python3) matches CI;
# curl for the Coursier launcher below; tmux for terminal sessions that outlive
# a VS Code window.
RUN apt-get update && export DEBIAN_FRONTEND=noninteractive \
    && apt-get install -y --no-install-recommends \
        clang clangd build-essential \
        python3 python3-venv python3-pip \
        curl ca-certificates unzip zip \
        tmux \
    && rm -rf /var/lib/apt/lists/* \
    # native/build.sh invokes `cc`; point it at clang instead of gcc.
    && update-alternatives --install /usr/bin/cc cc /usr/bin/clang 100

# Scala toolchain via Coursier: sbt, scala and scalac launchers on PATH.
# (Stainless bundles its own compiler; these are for ad-hoc compiles, the REPL
# and Metals.) The launchers for archive-distributed apps (scala, sbt) exec
# straight out of the coursier caches that were active at install time — jars
# under COURSIER_CACHE, extracted archives under COURSIER_ARCHIVE_CACHE — so
# install into world-readable shared caches; with the defaults they land under
# /root/.cache, unreadable at runtime. The overrides are scoped to this RUN:
# further fetches at runtime (e.g. scalac pulling compiler jars on first use)
# go to the user's own ~/.cache/coursier.
RUN arch="$(dpkg --print-architecture)" \
    && case "$arch" in \
         amd64) cs=cs-x86_64-pc-linux ;; \
         arm64) cs=cs-aarch64-pc-linux ;; \
         *) echo "unsupported architecture: $arch" >&2; exit 1 ;; \
       esac \
    && curl -fL "https://github.com/coursier/launchers/raw/master/${cs}.gz" | gzip -d > /usr/local/bin/cs \
    && chmod +x /usr/local/bin/cs \
    && COURSIER_CACHE=/opt/coursier/cache COURSIER_ARCHIVE_CACHE=/opt/coursier/arc \
       cs install --install-dir /usr/local/bin sbt scala scalac \
    && chmod -R a+rX /opt/coursier

# uv, which runs pocketbench (see pocketbench/README.md).
COPY --from=ghcr.io/astral-sh/uv:0.14.0 /uv /uvx /usr/local/bin/

# gh's login and the shell history, in volumes that a rebuild keeps (see
# devcontainer.json). The directories are made here, owned by vscode, so that
# fresh named volumes mounted over them inherit that owner.
# Bash writes each command to the history as it runs, not when it exits: the
# shells of a stopped container do not exit. HISTFILE is not exported: a nested
# bash, such as a tmux window, would inherit it, and the HISTFILESIZE=2000 at
# the top of .bashrc would then cut the kept history to 2000 lines.
RUN mkdir -p /home/vscode/.config/gh /home/vscode/.shell-history \
    && chown -R vscode:vscode /home/vscode/.config /home/vscode/.shell-history \
    && printf '%s\n' \
        '' \
        '# The history in a volume that a rebuild keeps (see .devcontainer/Dockerfile).' \
        'HISTFILE=/home/vscode/.shell-history/bash_history HISTSIZE=100000 HISTFILESIZE=100000' \
        'PROMPT_COMMAND="history -a${PROMPT_COMMAND:+; $PROMPT_COMMAND}"' \
        >> /home/vscode/.bashrc
