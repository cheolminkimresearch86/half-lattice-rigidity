# Verification summary (distribution v1.0.1)

These are recorded results from W17, W18-R and W18-R9; publishing this distribution is not a fresh kernel run.

| Measure | Recorded result |
|---|---:|
| Project modules rebuilt in W17 | 637 |
| Safe project declarations replayed in W17 | 9,858 |
| Included theorems in the W17 project replay | 7,962 |
| Explicit independent export targets, W17 plus R9 | 82 (75 + 7) |
| Manuscript-mapped declarations in the union | 115 (66 theorems + 49 definitions) |
| Distinct component names in the union of exports | 79,069 |
| Nanoda acceptance, W17 / R9 | 79,025 / 75,560 |
| Con-Ron verified acceptance, W17 / R9 | 76,618 / 73,190 |
| Reported nonpermitted axioms / sorryAx in audited scope | 0 / 0 |
| W18 warning audit | 1,100 of 1,100; 683 A, 417 B; no unresolved semantic or soundness-critical warning reported |

All seven supplementary arithmetic theorems passed the official Lean kernel and leanchecker, Nanoda 0.4.17, and Con-Ron 0.1.0 in verified mode, as recorded in the evidence. The two checked exports cover every entry in the specified 115-declaration manuscript map, not every project declaration individually. The release archive contains the coverage table, addendum, source restoration kit and seven theorem types.

The allowed logical axioms are propext, Classical.choice, and Quot.sound. Arithmetic hypotheses remain explicit, including RH and the gap condition where applicable. The literature notation for ES1/ES2 is connected to the formalized limits by the mathematical counting argument in the manuscript and evidence; the exact literature-form ESH equivalence was not added as a new Lean theorem in R9.

The W17 project-only rebuild used a new directory and environment on the same managed host, with pinned external dependency objects. lake comparator was unavailable due to the sandbox; independent specification modules and linking proofs were used. No new VM, full upstream source rebuild, independently verified compiler/runtime, or independent human reproduction is asserted. The original verify_all end-to-end convenience invocation was not separately completed; the recorded component runs were completed. The large pre-exported streams are not included. The checker implementations, proof export interpretation, natural-language formalization and external scholarly review remain relevant trust boundaries.
