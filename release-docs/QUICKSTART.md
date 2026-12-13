# Quickstart

Use Python 3.11+ with assertions enabled. Work in a clean checkout or extracted release directory; keep the originals unchanged. The verification script ignores the Git administration directory and Python bytecode caches and checks the complete release inventory.

## 1. Offline package check

```sh
python3 scripts/verify_release.py
```

This verifies the outer SHA-256 manifest, all three original archives, their internal manifests and the unchanged manuscript copies. It does not establish new mathematical or kernel verdicts.

## 2. Restore the original source tree

```sh
python3 scripts/restore_release.py /path/to/new-workdir
```

The destination must not exist. The script unpacks the three original archives and uses the W18-R `restore.py` to reconstruct W17 (2,330 tracked files plus the original manifest). The 73 upstream-modification wrappers are checked and removed for local building, without altering the frozen distribution.

After restoration, read:

- `W17/QUICKSTART.md`, `W17/ENVIRONMENT_LOCK.md`, `W17/DEPENDENCY_PROVENANCE.md`, `W17/REPRODUCIBILITY.md` for the pinned source build and independent checks;
- `W18-R/QUICKSTART.md` for the historical offline audit (`python3 -B verify_publication.py` from that directory);
- `R9/REPRODUCIBILITY.md`, especially route 2 (receipts) and route 3 (regeneration from source), for the seven additional targets.

The W17 build uses Lean 4.36.0 and pinned Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The frozen guide suggests Linux x86-64, at least about 20 GiB free working space and 12–16 GiB RAM for a comfortable repeat; these are planning estimates, not a measured minimum. The original run used staged dependencies. Do not update the dependency versions, reuse project objects for a clean rebuild, weaken the axiom policy, or skip failed targets. External download availability and the actual checks remain to be verified on the reproducer's machine.

## 3. Read or compile the manuscript

Copy `paper/` to a disposable location and follow its `README.md` / `build.sh`. The PDFs, TeX and BibTeX in this repository are unmodified v1.0.1 bytes; the R9 publication note is separately provided in `verification/r9/PUBLICATION_NOTE.md`. For formal verification coverage prefer the addendum over the earlier W18-R-only counts in the article.

## 4. Scope of the included evidence

The full-size W17 and R9 common proof streams are intentionally omitted. Regenerate them from the pinned source using the above instructions rather than treating the archived checker logs as a new run. See [VERIFICATION.md](VERIFICATION.md). The selected documents under `verification/` are exact copies from their respective historical ZIPs; relative paths inside them are relative to the original extracted archive, not necessarily to the convenience-copy directory.
