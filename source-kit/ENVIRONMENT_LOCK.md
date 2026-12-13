# W17 environment lock

## Observed host

This run used the existing Linux sandbox with a new directory, a new home, an empty environment before explicit settings, a separate temporary directory and a new cache directory. The main build ran on a different mounted volume from the previous project. The host kernel and system utilities remained shared. This is directory and process-environment isolation. No new virtual machine or security namespace was created.

| Component | Observation |
|---|---|
| Linux | Debian GNU/Linux 13.7, kernel 6.18.64, x86-64 |
| CPU | 9 logical processors exposed, AMD EPYC 9V74 model string |
| Memory | 10,206,448 KiB visible, approximately 9.73 GiB, zero swap |
| Build filesystem | ext4 on /dev/vdc, 20,957,446,144 bytes total, 6,528,983,040 bytes available at the 18:09:11 KST sample after upstream extraction |
| System tools | Python 3.13.5, Bash 5.2.37, Git 2.56.1, GCC 14.2.0, GNU binutils 2.44 |
| Release compiler tools | Clang and LLD 23.1.1 at 6dfe1677ab8dffbc6ec13d53a1e0215d75147689, leantar 0.1.20 |
| Rust | Neither rustc nor cargo was present in the isolated PATH. Both independent executables were supplied in the Lean release. No Rust toolchain was required or measured for building them here. |

The sample in `provenance/host.log` reports available resources at one point. It does not measure peak usage or establish a lower bound on required memory. An initial disk probe used an invalid combined flag. The recorded probe uses `df -T -B1`. The execution environment set C.UTF-8, Asia/Seoul, and one Lean thread per child process. The PATH placed the newly extracted release before system binaries. Direct paths to the previous project did not appear in the Lean import path.

## Toolchain and verifier identity

The original compressed Linux x86-64 [release asset](https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst) has 607,649,028 bytes. W17 took its local copy as an input, checked SHA-256 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb` against the frozen record and extracted it anew. The record is preserved in `provenance/w16/setup-notes.txt`. W17 did not fetch another release or compile the compiler. Build a fresh directory with this exact distribution and put its real bin directory first in PATH. An elan proxy directory by itself is insufficient for the binary checks.

| Tool | Pinned identity | SHA-256 of executable |
|---|---|---|
| Lean | 4.36.0, 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 | db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00 |
| Lake | 5.0.0-src+611c117 | 42678ccbc2605e2f892540dc7236e009fdd1224e823d104dfd72725d2f1a52d2 |
| leanexport | 3.1.0 | 8298d4412a1f8986b5dbfd1d9925211778d8d320fc47b72040c8fdfdd5b603d5 |
| leanchecker | Lean release commit above | 2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798 |
| nanoda_bin | 0.4.17, ammkrn/nanoda_lib 4c544ed4099c8227f07d5de77ad1e69fb0740a27 | 8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8 |
| con-ron | CLI 0.1.0, leanprover/con-ron cb54c9a4e5f604a678b0230f96b8358b9fd73c82 | 4e5616d94374cae37324dad2594f6230c2bb2297240249fc78ff508f3bc5acef |

The final four executables matched the archived W16 binary identities. The release recipe and upstream Cargo manifest references are listed in `audit/nanoda/sources.json`. The version labels for Nanoda and Con-Ron follow those source records and the matching binary digests. Invoking these CLIs with a generic `--version` switch did not supply a version number. The audit makes no independent assertion about the compiler used to produce their binaries.

## Verification

The release record includes `provenance/bin.sha256`, `provenance/ltar.sha256` and `provenance/audit.log`. The log covers eleven binary identities and both source and external object checks. See `DEPENDENCY_PROVENANCE.md` for cache scope, command options and limitations. Hashes of binaries and build inputs establish reproducible identity with these records. They do not prove the correctness of the binaries, operating system, hardware or any upstream build service.
