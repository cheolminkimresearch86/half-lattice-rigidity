# Combined independent coverage

The denominator is the exact ordered list of 115 distinct names in the v1.0.1 `THEOREM_INDEX.tsv`. Name comparisons use parsed components. The archive contains the underlying indices and the file `COVERAGE_115.csv` identifies each term by stream line, type ID, value ID and root mask. IDs must not be compared numerically across streams.

| Measure | W17 | R9 | Intersection | Union |
|---|---:|---:|---:|---:|
| Explicitly selected theorem names | 75 | 7 | 0 | 82 |
| Mapped entries in the exported closures | 108 | 11 | 4 | 115 |
| Expanded component names including imported prerequisites | 79,025 | 75,560 | 75,516 | 79,069 |

The last row counts distinct names, not distinct proof objects, paper theorems or independent checks. Of the 82 selected names, 57 appear directly in the map. The other 58 mapped entries are reached as dependencies. The 115 include 66 theorem bodies and 49 defining values. W17 alone carried 59 theorems and 49 definitions. The four overlapping mapped entries are `Work2.Arithmetic.lemma_three`, `Work2.Arithmetic.theorem_three`, `Work2.Model.localMoment_iff_bounded` and `Work2.Arithmetic.fullPairs`.

## How the union was established

1. Verified the W17 common-data ZIP, decompressed it and recalculated the raw digest, size and row count. Fresh indexing using the pinned W17 script yielded a byte-identical inventory, including 75 root records, 79,025 named entries and zero unassociated entries. Compared it to the W17 transcript hashes, statuses, checker configuration, proof IDs and per-name masks. The earlier checker runs on the joint 75-root stream were not repeated.
2. The original 75-root project graph reaches 6,012 local declarations. None of the seven new targets appears in that set or the previous raw stream. Selecting a theorem does not select every later result that applies it. The previous omission was a coverage boundary. All seven had earlier Lean evidence.
3. The seven roots reach 4,104 local declarations, 4,072 of them also in the W17 local closure. Every local reachability mask agreed with the new raw graph. The native replay checked this selected project set. The raw input also contains all needed external dependencies. Of the 44 newly represented names, seven are the roots, 25 are additional project prerequisites and 12 are upstream prerequisites. See `NEWLY_COVERED_NAMES.csv`.
4. The fresh export adds exactly the seven missing names to the map. `actual_strong_AH_gap` and `actual_ordinary_AH_consequences` use `actual_ordinary_AH_gap`. There are no other inter-root dependencies among the seven. The selected roots are acyclic. The 406 immediate dependency rows account for uses in the type and/or body of each theorem. No theorem was replaced by an axiom.

The historical W17 stream has SHA-256 `6ad9e3e3f6ab498f8a9fb68196896cfabf2881a82e074eab29923a015db98f75` and 710,218,493 bytes in 13,211,296 lines. Historical Nanoda reported 79,025 declarations, Con-Ron verified 76,618 and leanchecker accepted the same file. All three returned zero. See `logs/parents.log`, `baseline/` and `logs/evidence.log`. Project-wide W17 totals, the seven R9 results and the mapped denominator are separate scopes.
