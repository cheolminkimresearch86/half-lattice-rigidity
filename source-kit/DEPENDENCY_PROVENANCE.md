# Dependency provenance

## Boundaries

W17 used a new extraction of the pinned Lean release and a fresh installation of the external package artifacts. It did not bootstrap Lean or rebuild Mathlib from source. Full dependency source build status is **not performed**. All selected local Lean ports, adapters and specification modules belong to the project rebuild. The package cache described below contains only upstream dependencies.

The authoritative Lake lock is `port/lake-manifest.json`, SHA-256 `f753e47b7e35982daef06fea0c2fed0a394c363b0ef83b610728d7842979c6b5`. Use the resolved revisions even when the manifest's input revision is a branch. Never run a dependency update as part of this reproduction.

| Lake package | Exact Git HEAD | Tracked files | Available .olean files |
|---|---|---:|---:|
| Cli | 50810f72af7618bee62fe9800dc26e806c188703 | 12 | 0 |
| LeanSearchClient | 4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9 | 15 | 4 |
| Qq | ff055a2fcc835935e0ae607339b455a5f5896b4b | 35 | 14 |
| aesop | 66ff77cf0c4c898799e4b94d14db55f7a02d0c5a | 258 | 132 |
| batteries | b4b25a3886a16daacaf6615c2eea7170a6e8f458 | 291 | 187 |
| importGraph | 8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0 | 126 | 38 |
| mathlib | fc4f59e577feb1a4956671bc04ac18aaaf8cd842 | 9,498 | 8,731 |
| plausible | 054b228ce0ac61d767c6e71ba73a24728f191b72 | 35 | 13 |
| proofwidgets | 2f0f3520daeac2d9310ff25b7a877a0e5cdaa203 | 114 | 16 |

The counts describe the installation. They do not count the subset reached by particular proofs. The Cli checkout is locked even though this cache supplied no Cli module. The Mathlib count includes 18 locally built Cache modules.

## How the W17 inputs were obtained

1. The nine external Git working trees and their Git metadata were copied from the prior upstream dependency installation with every package's `.lake` directory excluded. The selected paths contained no Work 2 build output. These are shallow checkouts. All HEADs and configured origins matched the W16 Lake manifest. Read-only checks used Git object consistency checks, a clean status check and a direct comparison of each of 10,384 tracked working-tree entries with its Git blob identity. The comparison handles symbolic links and rejects links resolving outside each package. The check does not authenticate commit authors or validate missing history beyond shallow boundaries.
2. The old external archive pool held compressed artifacts from `https://cache.mathlib.org/mathlib4-master`. See the historical acquisition log in `provenance/w16/cache-restore.log`. W17 copied these 9,117 upstream .ltar files into a separate directory, 460,999,207 bytes in total. Their sorted SHA-256 list is `provenance/ltar.sha256`, itself SHA-256 `b02f9a6f91d78ce58950b83b7486a8fd700f6fcefcfc2fbbdaa65cc82bd0e2ba`. This is a local fingerprint of the W17 inputs. It does not constitute independent upstream authentication.
3. In `port`, W17 used `MATHLIB_CACHE_DIR="$D/archive" lake exe cache unpack` under the clean environment, with D denoting the private build root. The new cache utility build included Batteries.Tactic.OpenPrivate. The tool reported 9,116 decompressed files, one already available and successful completion. See `evidence/unpack.log`. No earlier unpacked package build was installed.
4. The audit found 9,135 external .olean files. The loop over .olean, .olean.private, .olean.server, .ilean and .ir payloads read 45,675 files comprising 6,521,002,608 bytes. None contained either tested historical directory literal. The pinned sysroot and external libraries contained no path shadowing a selected local project module. The Lake search path was confined to the new packages, the new sysroot and an empty project Lake library path. The source builder has its own fresh output directory.

## Audit instructions

From the project root, provision the distribution and dependencies in a disposable working tree. For an online restoration without the earlier machines, use `(cd port && lake exe cache get)` with the checked-in manifest and the pinned release selected. W17 used the offline unpack path above. The following core check expects the real Lean release bin directory first on PATH, Git, Python 3.11 or later and no inherited Lean or linker overrides.

```bash
python3 provenance/check.py
```

The exact input audit additionally supplies both archives. The two variables below refer to a release tarball and a directory containing exactly the recorded upstream archive set. A populated cache directory containing unrelated .ltar files will fail this stricter inventory check.

```bash
python3 provenance/check.py --distribution "$LEAN_RELEASE" \
  --archives "$UPSTREAM_ARCHIVES" --inspect-objects
```

The W17 full invocation exited 0. Omitting optional archive arguments skips those byte checks and reports the omission. The optional object scan computes fingerprints and searches for the literal strings `/workspace/scratch/` and `/workspace/library-files/work2-w11-build-cache/`. It does not inspect all possible path encodings or prove the absence of any runtime dependency. Compare the new output with `provenance/audit.log`. A different prebuilt cache affects binary reproducibility and needs separate analysis before claiming an identical installation.

The per-package source digest hashes the ordered Git tree entries as mode, space, raw path, zero byte and the 32-byte SHA-256 of each blob. The artifact digest hashes the sorted paths relative to the package's Lean library directory, each followed by a zero byte and the 32-byte SHA-256 of the payload. The recorded digests are evidence for comparison. The checks reject wrong binary identities, Git revisions, contents inconsistent with the checked-out commit, archive mismatches when supplied, and paths violating the selected checks.

## Vendored source and historical records

- Zeta23 derives from anthropics/formal-math commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`. The selected port and its notices are in `external/zeta436`. The notices cover the derived PrimeNumberTheoremAnd sources.
- The real-axis sign sources derive from smmercuri/zeta commit `4704234df2d97563936adcaf0b89e2f8955389f9`. See `external/realzeros436` and its license.
- The Dirichlet B and EP1 comparisons are documented under `provenance/w16/records/B-EP1.md` at revisions `1e8621ea3dfd6de2f103681c368395cca5504579` and `ad04520bb8a70795c480197c07c9dd8fd3c363bd`. These comparisons do not license any specialization of nonprincipal Dirichlet L-function statements to zeta.

The files under `provenance/w16` preserve selected upstream and historical records verbatim. References inside them use the historical project layout. Statements of earlier verification success are historical evidence only. W17 used the corresponding frozen local source bytes and did not redownload those original repositories. The project receipts and new proof checks determine the status of the integrated declarations.
