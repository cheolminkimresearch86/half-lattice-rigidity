# Multi-kernel verification · 13 December 2026

**Result.** All seven selected theorem bodies and their prerequisites passed. The fresh project replay used the 458 restored modules. All three serialized-input checks read one immutable joint export. The export SHA-256 before and after each process was `9fa891c6fdbb9f56dbdec2f9da66865852e12b56830d463c7d992000fef78d82`. No intermediate conversion was used.

## Actual execution

| Step | Evidence | Exit | Seconds | Peak RSS, KiB |
|---|---|---:|---:|---:|
| Lean 4.36.0, type and axiom queries | 7 matches | 0 | 2.3 | 4,590,304 |
| Lean, selected native kernel replay | 4,104 project declarations including 3,258 theorems | 0 | 180.6 | 5,808,976 |
| leanexport 3.1.0 | 7 theorem roots | 0 | 48.9 | 4,507,408 |
| Python stream index | 7 bodies and 0 orphans | 0 | 57.1 | 403,648 |
| leanchecker --from-export | Lean default kernel accepted the stream | 0 | 311.7 | 2,323,260 |
| Nanoda 0.4.17 | 75,560 named declarations | 0 | 133.9 | 699,044 |
| Con-Ron 0.1.0 --jobs=2 --verified | 73,190 accepted | 0 | 144.5 | 1,672,016 |

The processes overlapped. Do not sum times, memory peaks or checker counts. The stock leanchecker prints a verdict without a declaration count. It uses the same official kernel as the native replay. The two external checkers are distinct implementations.

## Per-root decisions

Each check column refers to the complete corresponding invocation. The native replay gives individual confirmations. For stream checks a decision is attributed by exact record identity, a nonempty type and proof, the closed index, the checker dispatch rules and acceptance of that stream. The checkers do not emit seven per-name transcripts. See `CHECKER_SCOPE.md` and `TARGETED_EXPORT_MANIFEST.md`.

| Work2.Arithmetic | Native | leanchecker | Nanoda | Con-Ron verified | Axioms |
|---|---|---|---|---|---|
| actual_ordinary_AH_gap | PASS | PASS | PASS | PASS | PASS |
| actual_strong_AH_gap | PASS | PASS | PASS | PASS | PASS |
| actual_ordinary_AH_consequences | PASS | PASS | PASS | PASS | PASS |
| actual_annulus_bound | PASS | PASS | PASS | PASS | PASS |
| exceptional_gap | PASS | PASS | PASS | PASS | PASS |
| exceptional_gap_of_full_short | PASS | PASS | PASS | PASS | PASS |
| vanishing_spacing_cutoff | PASS | PASS | PASS | PASS | PASS |

## Diagnostics and limits

* Nanoda reported zero errors. Its stderr was empty and all three axiom types printed. No `Unable to print axioms` diagnostic recurred. Hard rejection stayed active. The only configuration change relative to W17 was the input path.
* Con-Ron reported one informational message concerning the nested `Lean.Syntax` block. It says 30 generated records were checked by the fold and excluded from the file count. See `logs/conron.stderr`. This is the same diagnostic as in W17. There was no rejection or skipped target.
* The 73,194 serialized records include 1,123 inductive blocks. Expanding those into 1,123 types, 1,241 constructors and 1,125 recursors gives 75,560 names. The Con-Ron basis accounting reduces the serialized figure by four. None of the seven is a quotient primitive or generated constructor.
* The native reader saw 7,585 available safe project declarations and seven other records before the targeted selection. This latter seven is unrelated to the seven named targets. All seven selected roots were safe theorems. No unsafe, partial or axiomatic project entry was accepted as a dependency.
* All 458 module logs agreed with W17 byte for byte. No additional compiler warning text appeared. Earlier warnings remain visible in those logs. R9 did not repeat the historical warning classification.
* The source of the two Python inventory scripts differs in scope. Neither is used as an alternative to type checking. The command vectors, times, output digests, two channel logs and statuses are in `logs/`. The export stdout is the companion stream. The W17 records under `baseline/` are earlier evidence.
