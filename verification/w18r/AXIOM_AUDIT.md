> **W18 evidence guide.** This is the original W17 record below. Paths in the record start at the restored W17 directory. The run described here is the archived W17 run. See REPRODUCIBILITY.md in the publication kit for the W18 checks.

# Axioms and dependency direction

## Coverage

From the freshly rebuilt library, audit/Terminals.lean emitted 298 distinct named queries. Their full types and axiom lines matched the W16 transcript. audit/Dependencies.lean collected transitive axioms for all 9,858 contributing safe declarations, including 204 defined by the nine W16 modules. The environment and direct dependency reports matched W16 byte for byte. The full dependency transcript has SHA-256 `b7d054f3f4b7e64c0d93da96671dc067033a33090403ba6dc5e96cd1c6048ddf`.

| Exact axiom set | Whole library | Nine W16 modules |
|---|---:|---:|
| None | 431 | 10 |
| propext | 1,527 | 15 |
| Quot.sound | 5 | 0 |
| propext, Quot.sound | 449 | 6 |
| propext, Classical.choice, Quot.sound | 7,446 | 173 |
| Total | 9,858 | 204 |

Among the 75 selected theorem bodies, 74 use all three allowed names. Work2.Arithmetic.SafeGrid.scan_le uses propext and Quot.sound. The independent expression inventory gave the same distribution. The scope excludes compiler bookkeeping and does not imply that each declaration needs every logical principle it uses.

The new kernel replay rejected any project axiom by construction. Lean's collection was enforced using an explicit subset test on every safe item. No sorryAx, custom mathematical axiom, Lean.ofReduceBool, Lean.ofReduceNat or other extra trust axiom was found. Arithmetic uses RiemannHypothesis as an explicit assumption. The density-one theorem also retains its gap hypothesis. Neither is a global axiom.

## Direction and circularity

The safe local graph records references from declaration types and values. All direct local references were resolved. No positive-length path in that graph leads back to any of the 75 selected theorem roots from itself. The broad eighth moment, normalized bound, physical moment and ordinary and factorial error paths exclude the final modulus specification, final height proof, qualitative witness-selection route and downstream corollary. The two safe equivalences do not use the two final accuracy claims. The corresponding correctness theorems use the established equalities. The original proofs are independent of the new W16 endpoints. The checks are implemented in scripts/evidence.py, scripts/graph_audit.py, and spec-check/verify.py.

The direct graph is a separate diagnostic from kernel checking. The package edges in the export inventory capture co-export requirements and cannot be read as a theorem dependency cycle. Declaration references of recursive and inductive definitions may legitimately behave differently from theorem references.

## Evidence

See evidence/run/logs/terminals.log, dependencies.log, environment.txt, paths.log, graph.log, specification.log, regression.log and evidence/run/root-paths.tsv. The complete selected set and raw associations are in evidence/run/inventory. Run `python3 scripts/graph_audit.py fresh17` to regenerate the local root table on a new build.

## v1.0.1 receipt comparison

The new reader checked the transitive result strings, including wrapped lists, for all 298 terminal queries. Two have zero axioms, two have one, one has two and 293 have three. The nine article results and the two effective statements have the three listed in the statement index. It also checked every stored project DECL line, including all 204 W16 declarations. This is a comparison of existing W17 outputs, not new Lean elaboration. See revision/regression.log and revision/graph.log.
