# From a bound to its formal evidence

All paths refer to the tree produced by `restore.py`. The ledger contains 174 links, with one row per estimate and declaration association. Multiple rows for a constant distinguish its definition, inputs and uses. A source location is a file and one-based line. Cross-check the named declaration in `evidence/run/logs/dependencies.log`. The export line refers to the uncompressed common proof stream. A blank export line confers no independent checker claim.

| Mathematical step | Principal Lean entry points | Inspection point |
|---|---|---|
| F1 | `effective_broad_eighth` and `effective_physical_moment` | Width, integration window, far-cell contribution and moment powers |
| F2 | `W15FourierWeil`, `W15FourierMoment` | Support after merging, universal Fourier bounds and poles |
| F3 | `W15Smooth`, `prime_off_diagonal_rational` | Derivative order at original width and cutoff mass |
| F4 | `diag_wick_rate`, `W15Ordinary` | Diagonal mismatch, off-diagonal estimate, subset expansion and actual-zero error |
| F5 | `W15OccInvert` | Ordinary to factorial via label identifications |
| F6 | `W15Code` and `W15Final` | `effectiveTensorModulus` and `effectiveTensorModulus_spec`. The invalid branch is 3^8. A positive accuracy assertion needs a valid probe. |
| F7 | `W14TensorThreshold`, `W14Cumulative`, `W14CertificateBridge`, `W14SingleRate` and `W15Final` | `singleRateFloor` applied to that particular modulus. The rate hypothesis is supplied, not retained in `effectiveV0_spec`. |
| W16 | `W16SafeN`, `W16SafeGrid`, `W16SafeV` and `W16EffectiveMatch` | Coordinate traversal computes the same maximum. Both program equalities precede the corresponding RH guarantees. |

Exact namespaces, source lines and types are in [the index](THEOREM_INDEX.tsv) and [type record](TYPE_EXTRACT.txt). In particular `tensorGridFloorSafe` is in `Work2.Arithmetic`, while `singleRateFloorSafe` and the two safe public functions are in `Work2.Arithmetic.CountBridge`. The original and reference tensor moduli are equal as functions, including invalid inputs. The two heights agree for every rational input. Only positive rational inputs have the S2 guarantee.

## Direction of dependence

The recorded project graph contains 1,342 declarations in the inclusive closure of the wide estimate, and 1,481 in that of the physical moment. Both exclude `TensorModulusSpec`, `tensor_modulus_exists`, `physical_cap_from_tensor`, `lemma_three`, the final modulus, its correctness theorem and `effectiveV0_spec`. The graph test is in `trace_revision.py`. Section 5.1 appeals to the new rate on a zero-frequency test only **after** Section 4 has closed S1 using the independent eighth moment. S1 reaches 2,150 local declarations, S2 reaches 4,386 and the reference guarantee reaches 4,456. These sets overlap. This is a project-local check of the recorded proof graph, supplemented by inspection of the explicit constants. It does not extract heights from a qualitative limit.
