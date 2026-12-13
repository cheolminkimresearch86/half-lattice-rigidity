# Reproducing the targeted run

## What is required

This is an addendum to the W18-R publication kit. The companion archive carries the actual seven-target stream, compressed. Neither Lean nor the two external checkers are bundled. The test host used x86-64 Linux, a separate working tree, pinned Lean 4.36.0 from the official Linux release, Python 3 with hashlib.file_digest, Git, Bash, GNU coreutils, unzip, tar and zstd. Allow 20 GiB of working space and 12–16 GiB of RAM for a similar parallel regeneration as a conservative planning estimate. Less may suffice. The pre-exported route needs much less disk. It requires neither Mathlib installation nor a project build. No new VM isolation is claimed.

### Route 1 · Check the seven proofs directly

Verify each ZIP against its distribution digest before extraction. In a clean extraction of the proof companion, put the official release bin directory first on PATH, then run

```sh
sha256sum --quiet -c SHA256SUMS
bash recheck.sh "$PWD/../fresh-seven"
```

This command expands the stream and verifies its digest before and after each process. It uses the same indexer and kernel invocations as the recorded run, in series to reduce memory. The helper compares output to the expected logs. Review any divergence before drawing a conclusion. An output-order difference can trigger this strict regression check. A match to stored logs without executing the checkers is insufficient. The original R9 execution used `run.py` in parallel. Only the unpack and executable check branch of the separate convenience shell wrapper was exercised after packaging.

### Route 2 · Read the receipts and reproduce the mapping

Use an empty working directory. In the commands below, `ADD` names the absolute path of the extracted addendum and `PUB` the absolute path of the extracted W18-R publication archive. Do not edit either. Use the file digests in `PARENT_ARCHIVES.tsv`.

```sh
set -euo pipefail
(cd "$ADD" && sha256sum --quiet -c SHA256SUMS)
(cd "$PUB" && sha256sum --quiet -c SHA256SUMS)
python3 -B "$PUB/restore.py" W17
(cd W17 && sha256sum --quiet -c SHA256SUMS)
cp -a "$ADD" review
python3 -B review/local_graph.py W17
python3 -B review/evidence.py W17
cmp review/COVERAGE_115.csv "$ADD/COVERAGE_115.csv"
```

The evidence reader rewrites derived tables in the disposable copy. It checks the two recorded verdict sets, the proof and value pointers for mapped entries, the body reachability masks, target identities, native type, dependency and axiom outputs and independent counts. For the full W17 index comparison, extract the separate W17 common-data archive into `common` and run the following once. It reconstructs the graph without running the old 75-root kernel jobs.

```sh
(cd common && sha256sum --quiet -c SHA256SUMS &&
 zstd -dq terminals.ndjson.zst && sha256sum --quiet -c RAW.sha256)
python3 -B W17/scripts/export_inventory.py common/terminals.ndjson old-index
diff -qr old-index W17/evidence/run/inventory
```

The W18-R correspondence checks are `check_alignment.py`, `regression.py` and `trace_revision.py`. See `logs/regression.log` for the comparisons. The script that reclassifies the 1,100 historical warnings is outside R9.

### Route 3 · Regenerate the raw data from the four source modules

Use the restored W17 tree above. The downloaded Lean tarball must have the digest in `logs/toolhash.txt`. The nine dependency revisions come from the restored manifest. No `lake update` is used. The following commands summarize the actual procedure. New runs must write to empty directories. The parent archives contain no usable set of compiled project objects.

```sh
set -euo pipefail
root="$PWD"
curl -fL -o lean.zst https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst
echo '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  lean.zst' | sha256sum -c -
tar --zstd -xf lean.zst
export PATH="$PWD/lean-4.36.0-linux/bin:$PATH"
mkdir -m 700 home tmp archive new
cp "$ADD"/{prepare.py,get_pins.py,run.py,inventory9.py,local_graph.py,evidence.py,THEOREM_INDEX.tsv,targets.json,ReplaySeven.lean,QuerySeven.lean} new/
cp -a "$ADD/baseline" new/
cp "$ADD/cleanenv.template" cleanenv
chmod 700 cleanenv
cp -a W17 stage
python3 new/get_pins.py stage
(cd stage/port && MATHLIB_CACHE_DIR="$root/archive" lake exe cache get)
./cleanenv python3 -B stage/provenance/check.py --archives "$root/archive" --distribution "$root/lean.zst" --inspect-objects
python3 -B new/prepare.py stage
./cleanenv python3 -B stage/scripts/build_r9.py --targets "$root/new/modules.txt" --build-dir "$root/out" --jobs 6
./cleanenv python3 -B new/run.py stage out all
python3 -B new/local_graph.py W17
python3 -B new/evidence.py W17
sha256sum out/seven.ndjson
```

`prepare.py` checks the 637-source roster before generating a new Python driver in stage/scripts. It replaces the full-build inventory guard by equality with the 458-module import closure, removes the unrelated aggregate entry and preserves per-module compilation. No theorem source is patched. `run.py` checks all generated object hashes, sources and receipts against W17 before using the rebuilt objects. Strict identity is intentional. A different byte sequence needs investigation, not a presumption of a mathematical failure. `ReplaySeven.lean` derives from W17 `audit/Replay436.lean` and filters the project replay to the dependencies of the seven names. It requires each root to be absent from the base, present as a theorem in the input and unchanged after replay. It uses Lean's module reader as verification tooling. It is not imported by the mathematical project.

The audit used the recorded clean environment for the Lean worker processes. All command records retain original paths for provenance. Use the fresh absolute paths for a rerun, particularly in Nanoda's JSON. The original download cache may be on a different volume. No compiled project files outside `out/lib` are needed. The matching W17 receipts in the archive are comparison data, never a Lean search path. All source work and all checker runs were performed with the separate kit scripts. The complete block above is a transcription for a fresh machine, not an additional execution of the entire workflow.
