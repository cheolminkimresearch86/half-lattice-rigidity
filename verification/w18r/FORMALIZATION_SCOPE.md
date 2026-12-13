# Scope of the formal verification

## Which claims the records support

The [theorem map](FINAL_THEOREM_MAP.md) covers all nine numbered results of the main manuscript and both supplementary theorems and distinguishes the qualitative correlation limit, the dyadic rate, the real-parameter transfer, its sequential consequence and the two algorithms. Each listed target has a checked comparison proof. The [alignment note](FINAL_MANUSCRIPT_ALIGNMENT.md) explains the interfaces and the changed statements.

The three specification modules in `external-checks/` are `W16ProcessSpec.lean`, `W16ArithmeticSpec.lean` and `W16EffectiveSpec.lean`. The corresponding `Match` modules prove connections to the implementation. The targets use shared configuration, counting, coordinate and cutoff definitions. They do not assume the corresponding terminal proof. W17's `evidence/spec-check.log` records the following project-local dependence counts. Counts include each starting declaration and can overlap.

| Specification module | Safe declarations | Local closure | Selected terminal proofs in closure |
|---|---:|---:|---:|
| W16ProcessSpec | 32 | 44 | 0 |
| W16ArithmeticSpec | 27 | 616 | 0 |
| W16EffectiveSpec | 9 | 630 | 0 |

All 15 comparison proofs in this map lie among the 75 selected export roots. The 15 rows represent several parts of the same results. The independent checks used the same exported proof data. The Lean kernel replay covered the project locally. The external checker counts overlap and describe different accounting conventions. No additional kernel run, full build or comparator acceptance is attributed to W18. The W17 comparator probe was blocked by the system's sandbox permissions. There is no independent machine translation of the manuscript.

## Supporting results and prose

The following additional statements have W17 native Lean replay, type and transitive axiom records. Their declarations are absent from the 75-root proof export. They must not be described as separately approved by both independent checkers. The namespace for every entry is `Work2.Arithmetic`. Their precise hypotheses and conclusions appear in [the type extract](TYPE_EXTRACT.txt).

| Manuscript topic | Declaration |
|---|---|
| Ordinary and strong AH-Pairs imply the gap premise under RH | `actual_ordinary_AH_gap`, `actual_strong_AH_gap` |
| Consequences with the ordinary AH-Pairs premise | `actual_ordinary_AH_consequences` |
| Short-pair mass away from zero is bounded by defect mass | `actual_annulus_bound` |
| Positive upper density of nonsimple zeros or of short pairs forces exceptional gaps under RH | `exceptional_gap`, `exceptional_gap_of_full_short` |
| Vanishing physical spacing cutoff | `vanishing_spacing_cutoff` |

The comparison does not assign independent Lean targets to the abstract doubled sequence illustrating the gap condition alone, the discussion of sparse changes to typical realizations, the cited numerical location of the first zero, historical attributions or results on other half-integer bins inferred with external literature. Editorial explanations, priority assessments, the order of arguments in print and software performance observations have their own forms of evidence. A terminal proof can use a different construction from the prose. Formal proof of a conclusion does not certify each intermediate sentence in print.

## Offline evidence reader

Run the following from the directory containing `check_alignment.py`. Supply the directory containing the extracted W17 `SHA256SUMS` and the revised manuscript TeX. Use a fresh output directory outside the frozen W17 tree. Python 3.10 or higher with the standard library suffices.

```sh
python3 check_alignment.py /path/to/W17 /path/to/manuscript.tex --out /tmp/work2-map
```

The script verifies the pinned W17 checksum manifest and the digests of the specific files it reads. It checks eight command exit receipts and the kernel replay summary. It parses the 9,858 safe-declaration axiom records and the local dependency graph. It checks the 15 bridge connections, absence of terminal proofs from the three specification closures, candidate independence of both general equivalences, and the direction of the moment-to-rate dependencies. For each bridge it requires the target and implementation to be present under its bit in the W17 export inventory. The script reads that inventory without parsing the full common proof file. It does not perform a new proof check.

The generated `THEOREM_INDEX.tsv` covers 115 distinct declarations. Of those, 108 occur in the export and 50 are direct roots. These numbers describe this selection alone. The 114 declarations with all three allowed axioms and `Work2.Arithmetic.occLoss` with `propext` alone account for every row. The first two implementation lemmas for L1 and L2, the local-moment equivalence, `fullPairs` and `TensorModulusSpec` lack individual terminal-query blocks. Their source and dependency locations are included and flagged in `TYPE_EXTRACT.txt`. A blank direct-root field can still correspond to a transitive export dependency.

The generated `STATEMENT_DIFF.md` records both complete file hashes and the raw nine-block comparison. The reader fails on changed numbered blocks, missing source or evidence, a changed mapping, or an unexpected axiom. If an adjacent `.aux` file is present it also checks the nine numbers against LaTeX output. Its text extractor handles the source conventions of these two files only. It cannot interpret macro changes, detect semantic edits outside those blocks or certify the supplement. Always verify the full manuscript and package hashes separately.

**Reader control.** An isolated copy of the TeX changed the doubled-window radius in Corollary 1 from δ_M/2 to δ_M/3. The original passed the alignment reader with exit code 0 and the altered copy returned 1 with a review request. This tests change detection for a raw statement block. It does not test a kernel or establish the mathematical effect of the edit.

**Packaging control.** The W18 evidence reader also ran on a separate W17 tree restored with the package's `restore.py` from `source-kit.zip`. All three generated files matched byte for byte when supplied the same manuscript without the optional LaTeX auxiliary file. This checks reproducibility of the evidence comparison, without rebuilding the Lean project.

### Reconciling two bridge counts

The 15 result links above and the 16 match roots used by the warning reader differ by one supporting equality. Work2.W16.Arith.physical_count_match (external-checks/W16ArithmeticMatch.lean:121) identifies the physical multiplicity denominator with Zeta23.Ncount 0 T under RH for T at least one. It is indexed as an auxiliary declaration in THEOREM_INDEX.tsv. The W17 independent specification reader checks its edges to Work2.W16.Arith.count and Zeta23.Ncount. It has no separate numbered manuscript theorem. The W18 offline driver also checks the receipt for this sixteenth root.

## v1.0.1 analytical and editorial checks

The article and supplement now distinguish paper derivations, implemented bounds and cited comparators. Details are in ANALYTIC_INPUT_PROVENANCE.md. The formal specification comparison is frozen. W18-R checks all nine main statement blocks and both supplementary statements against the v1.0.0 raw blocks using edition_check.py. Only the N_rate and δ_M renamings are normalized, with fixed occurrence counts. Neither program checks the correctness of an argument written in prose. The corresponding human review is recorded in EFFECTIVITY_INDEPENDENT_REVIEW.md.

The current export coverage report includes complete native signatures for the seven additional theorems. The absence of those auxiliary conclusions from the 75-root closure is documented, with no change to target selection. The mixed determinant wrapper in the analytic input matrix is an auxiliary result outside the 115-row table. The implementation uses the components directly.
