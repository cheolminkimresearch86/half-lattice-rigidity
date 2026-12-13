# W18-A · Lean build warning audit

**Result.** All 1,100 warning events in the W17 project build have an inventory row and a disposition. None remains unclassified. The review found no unresolved warning that calls the soundness of the checked proofs or the intended theorem statements into question. There are still 1,100 warnings in the frozen logs. No proof, import, computation, linter setting or checker option was changed.

| Unit counted | Observed |
|---|---:|
| Lean module build transcripts, including the entry point | 637 |
| Modules emitting at least one warning | 295 |
| Warning events | 1,100 |
| Source coordinates (module, line, column) | 936 |
| Distinct messages including location | 1,097 |
| Distinct message bodies without the location header | 278 |
| Diagnostic subtypes under the documented classification | 21 |
| Events inside a unique declaration range | 1,091 |
| Distinct declarations at those locations | 540 |
| Events at import statements | 9 |

## Counting and provenance

The input is the restored W17 source and evidence tree. Its ZIP has expected SHA-256 `ab002d6245858a105794c3f4060d3d7de03769595dc6f10426be908d3cacb427`. The script pins the SHA-256 of the unpacked `SHA256SUMS` and checks every one of its 2,330 entries. It verifies module source hashes, command receipts, object digests in the receipts and zero statuses. Each of the 637 module logs matches its W16 digest in the included baseline manifest. This is a regression comparison. Only W17 module logs contribute events.

The recorded commands invoke Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, with `lean -j1 -o OBJECT SOURCE`. The working directory, arguments, timestamps and exit status of each invocation are in `evidence/run/module-run/<module>.json`. Of the 1,100 events, 1,038 arise in `port`, eight in `external-checks` and 54 in `external`. The population is Lean project compilation. Separate checker output, damaged-input controls and ancillary tooling runs are outside this count.

The extractor starts each event at a file, line and column header. It retains the exact Unicode text, newlines, blank lines within the diagnostic, hint diffs and linter notes. It stops at the next diagnostic or unrelated command output. Boundaries include axiom prints, two standalone decimal evaluations and a separate ring tactic suggestion. Line terminators after the last content line are excluded. Hints about silencing an unused binding are part of that diagnostic. They are not additional warnings. The module counts and the ordered list of all module names, log offsets and headers match `evidence/run/modules.tsv` and `evidence/run/warnings.tsv` exactly. There were no unmatched warning lines.

There are 773 locations with one event, 162 with two and one with three. Some linters overlap. For example two independent diagnostics can refer to the same tactical. Three exact location-bearing messages occur twice each, at `Model.lean` 78:32 and `W9PrimeOffDiagonal.lean` 155:46 and 155:55. Their separate offsets are preserved in W0193–W0194 and W1005–W1008. The report counts emitted events without deduplication.

## Reproduction

Run these commands from the directory containing this file with Python 3.11 or later. Use the fully restored W17 tree, after the source package has restored the exact frozen bytes. Choose a new output path. The supplied metadata suffices for this replay. No Lean build or download is required.

```sh
python3 audit.py /path/to/restored-W17 /path/to/new-report
for f in WARNING_INVENTORY.csv COUNTS.json MESSAGE_FREQUENCIES.csv MODULES.csv \
         REACHABILITY.csv TARGETS.csv SEMANTIC_REVIEW.csv REVIEW_PATHS.csv
do
    cmp "$f" "/path/to/new-report/$f" || exit 1
done
```

The report generator rejects changed inputs, unrecognized diagnostic forms, duplicate or missing mappings, inconsistent evidence and optimized Python with disabled assertions. It uses the recorded editorial judgments in `case-review.tsv`. Reproducing the files demonstrates the evidence joins and arithmetic. It does not automate the human mathematical interpretation of a premise.

To regenerate the two Lean metadata reports independently, use the locked Lean and Lake environment described in W17 and a built W17 project with populated `fresh17/lib` and configured `port`. The first argument is the build root, the second is the root of the restored evidence tree. They can coincide. The third argument must be a new directory.

```sh
bash ranges.sh /path/to/built-W17 /path/to/restored-W17 /path/to/new-metadata
```

This optional command checks all 2,817 W17 artifact digests before reading the existing objects. It then runs `WarningRanges.lean` and `ReviewTypes.lean` and compares both reports byte for byte. The W18 run returned 0 and reproduced both files. See `lean-metadata.log`. A mismatch on another host is a stop for provenance review. This metadata step does not replace the recorded W17 kernel replay. W18 did not rebuild the project for warning analysis.

## Reading the evidence

* `WARNING_INVENTORY.csv` uses stable identifiers W0001 through W1100. The number is the one-based row in the headerless W17 warning index. Log offsets are one-based and inclusive. Source lines are one-based and columns are Lean's zero-based columns. Use a UTF-8 CSV reader with multiline support. Counting physical lines in the CSV is incorrect.
* `WARNING_CLASSIFICATION.md` specifies the subtype and risk decisions. `MESSAGE_FREQUENCIES.csv` gives the frequency and all IDs for each of the 278 exact location-stripped bodies. Identical text can occur in different binding contexts.
* `WARNING_DEPENDENCY_IMPACT.md` explains how to read the declaration, module, executable and exported dependency evidence. `WARNING_RESOLUTION_STATUS.md` records dispositions and limits. `COUNTS.json` provides the aggregate results.
