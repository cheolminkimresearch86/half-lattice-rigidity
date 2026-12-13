# Fresh source build

## Result

The W17 build started at 18:08:25.733 and finished its environment audit at 18:16:44.522 KST on 2026-12-12. Elapsed time was 498.79 seconds. The runner compiled all 636 selected components, including all 627 W15 components and nine W16 modules, then the entry point. All 637 Lean processes exited 0 with no missing or blocked module. The new topological runner is scripts/w17_build.py. Its release entry is scripts/build_project. Component imports, source hashes and dispatch details are in evidence/run/inventory.json, modules.tsv and module-run. The root and its receipt are separate from the 636 component receipts.

Each .olean hash, source hash and dependency fingerprint for the 636 components agreed with the W16 receipt. The historical release did not issue a separate receipt for the import-only entry point. Its source hash came from the frozen manifest. Its newly generated .olean was also compared after the build to the surviving local W16 byte copy. Both yielded `bc12d6f5a67c6512f7f1aaedb350c739f35222f677c4223187d6f73861d8d628`.

| File set | Count | Scope |
|---|---:|---|
| Main .olean files | 637 | 45,430,584 bytes |
| IR files | 545 | Files emitted by this release |
| Private parts | 545 | Module-system sidecars |
| Server parts | 545 | Module-system sidecars |
| Signature parts | 545 | Module-system sidecars |
| All generated library files | 2,817 | 260,760,888 bytes |

All 2,817 relative names and byte digests matched the old local library in the post-build comparison. This comparison is supplementary. The ZIP authenticates the historical component receipts, not a historical manifest for all sidecars. Every W17 library file is hashed in evidence/run/all-objects.sha256. Use `python3 scripts/object_inventory.py fresh17` on a third-party run, then compare its file with the archived list. To inspect the build-only data, use `python3 scripts/module_report.py fresh17`.

## Diagnostics and resource use

All 637 compiler transcripts matched their previous W16 archive hashes, including the root transcript. There were 1,100 warning headers in 295 modules. These include deprecated APIs, unused arguments, redundant tactics and linter feedback. The exact locations and full text are preserved in evidence/run/warnings.tsv and the corresponding per-module logs. No source was changed to hide these diagnostics. The module-log scan found no error or proof-placeholder alert. The collected axiom and kernel checks are the substantive proof controls.

At five concurrent jobs and one Lean worker per source, the module children consumed 2,011.76 user and 316.46 system CPU seconds in total. The largest single module process was the import root with 4,354,360 KiB maximum RSS. Process peaks are not additive. The longest individual compilation was Zeta23.ThmE.IntMuChi at 69.50 seconds. See evidence/module-report.log. The release stores logs and receipts, excluding reproducible local binaries.
