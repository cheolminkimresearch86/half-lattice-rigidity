# Transitive axiom audit

All seven declarations have exactly the same three transitive logical axioms. This includes the full proof of each result. The assumption `rh : RiemannHypothesis` is an input of every type. Ordinary AH-Pairs, Strong AH-Pairs and the gap hypothesis occur only where shown in `DECLARATION_TYPES.txt`. None is an axiom.

| Work2.Arithmetic theorem | propext | Classical.choice | Quot.sound | Additional axioms |
|---|:---:|:---:|:---:|---:|
| actual_ordinary_AH_gap | yes | yes | yes | 0 |
| actual_strong_AH_gap | yes | yes | yes | 0 |
| actual_ordinary_AH_consequences | yes | yes | yes | 0 |
| actual_annulus_bound | yes | yes | yes | 0 |
| exceptional_gap | yes | yes | yes | 0 |
| exceptional_gap_of_full_short | yes | yes | yes | 0 |
| vanishing_spacing_cutoff | yes | yes | yes | 0 |

## Cross-checks

1. `QuerySeven.lean` imports the four modules, queries each theorem and asks Lean for its transitive axioms. The output matches the W17 terminal ranges verbatim. The direct type and proof dependencies also match the records in the serialized stream. The direct union agrees with the local and upstream lists for each name in the native W17 log.
2. The native replay required actual theorem bodies. Every local name selected from the compiled objects was safe and total. The replay rejected local axioms and checked that the reconstructed theorem records equal the originals. The tooling's use of Lean's low-level module reader is outside all mathematical imports.
3. The raw index tests both explicit reachability and the larger co-export package closure for each root. Both independently recover the three axioms. All 13,352 definitions in this export are tagged safe. The remaining opaque values are present. There is no sorryAx, new mathematical axiom or additional computation axiom such as Lean.ofReduceBool or Lean.ofReduceNat.
4. Nanoda used hard rejection of unpermitted axioms. Its raw output includes their types. The options to print to stdout and print axioms are both enabled. The checker transcript is `logs/nanoda.stdout`. The operative configuration is `logs/policy.json`. The similarly named `logs/nanoda.json` records invocation and resource usage.

No claim is based on the number of axioms alone. The theorem statements, the admissible axioms as typed, native replay and independent checks serve different purposes. This audit relates to the named closure and does not assert that every statement in the project uses all three axioms.
