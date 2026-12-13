> **W18 evidence guide.** This is the original W17 record below. Paths in the record start at the restored W17 directory. The run described here is the archived W17 run. See REPRODUCIBILITY.md in the publication kit for the W18 checks.

# W17 multi-kernel verification

## Execution ledger

The replay, raw export, three raw checkers, environment audit, terminal query, computation runs and full-dependency audit used the W17 build. The raw input did not exist in the new output directory before this run. The recorded hash was checked before each raw verifier and again after all returned. The selected theorem names and source modules are recorded in evidence/run/logs/targets.json. Logs referenced below are relative to evidence/run/logs. Each process has arguments, output paths, timestamps, resource usage and exit status in evidence/run/commands. The build commands are recorded separately under evidence/run/module-run.

| Check | Result | Exit | Seconds | Maximum RSS, KiB |
|---|---|---:|---:|---:|
| Lean 4.36 kernel replay | 9,858 safe declarations including 7,962 theorems | 0 | 199.63 | 4,914,172 |
| Full dependency and axiom audit | 9,858 safe declarations | 0 | 250.87 | 4,772,944 |
| leanexport 3.1.0 | 75 of 75 target bodies, 17 input modules | 0 | 169.90 | 4,263,284 |
| leanchecker --from-export | Lean default kernel accepted the solution | 0 | 315.78 | 2,351,428 |
| nanoda_bin 0.4.17 | 79,025 declarations, no reported errors | 0 | 163.62 | 742,616 |
| con-ron 0.1.0 --jobs=2 --verified | 76,618 declarations accepted | 0 | 137.02 | 1,773,428 |
| Independent Python inventory | 75 roots, zero unassociated items | 0 | 44.36 | 314,960 |

The inputs overlap. Do not sum the counts or concurrent elapsed times. No separate count is emitted by the stock leanchecker in this mode. The stock checker and the native replay both use the official Lean kernel. Neither is a third external implementation.

The Lean replay read 637 fresh local modules including private parts. The initial set included 9,861 safe entries. Three entries were already present with structurally identical ConstantInfo in the base formed from 239 external imports. Unequal collisions are errors. Removing those three leaves 9,858, including 7,962 theorem declarations. Fifteen compiler or unsafe records are outside that count. Work2, Zeta23.LinAlg and Zeta23.Prelude.InstancePriorities introduce no additional safe entries. Hence the environment census has 634 contributing modules. See replay.log, environment.txt, dependencies.log and lowering.log.

## Raw identity and coverage

The stream comprises 710,218,493 bytes and 13,211,296 lines, SHA-256 `6ad9e3e3f6ab498f8a9fb68196896cfabf2881a82e074eab29923a015db98f75`. It matches the W16 release hash and root, type and proof IDs. The export contains 18 earlier theorem roots and 57 W16 theorem roots. The inventory parsed 12,643,629 expressions, 76,622 serialized declaration records including four quotient records, and 79,025 named entries after expanding inductive packages. Packing the 1,138 types, 1,263 constructors and 1,140 recursors into 1,138 groups removes 2,403 individual records. The remaining four-record difference between the serialized census and the reported Con-Ron count equals the quotient-package size. The two checkers' report formats are kept distinct. These comparisons do not rely on guessing a one-for-one checker count.

The full index in evidence/run/inventory/declarations.tsv records the numerical name identifier, name components, kind, stream line, type and body or rule indices, referenced names and package edges. Its final mask identifies the roots whose expanded closure contains each declaration. Bit positions are zero-based in roots.tsv. A package edge may include other members needed for a quotient or inductive package. An association denotes export coverage, not a separately minimal logical dependency. Every root was found as a theorem with a body. The local graph, exported closure and per-root transitive axiom sets can be cross-checked independently.

## Output and policy

Nanoda used the pinned hard unpermitted-axiom error and the explicit allowlist, with both pp_to_stdout and print_axioms enabled. Its standard output printed the types of propext, Quot.sound and Classical.choice and reported successful checking. Standard error was empty. There were zero reported type errors and zero output errors in the production run. The old “Unable to print axioms” warning did not recur. No setting hid diagnostics. The isolated rejection of propext under a reduced policy is preserved separately.

Con-Ron reported one informational message about in-process handling of Lean.Syntax. The fold checks 30 generated records as declarations outside the file-record count. This is the same diagnostic as W16. The production stdout and stderr for all three readers matched W16 byte for byte. See nanoda.json, nanoda.stdout, nanoda.stderr, conron.stdout, conron.stderr, leanchecker-run.log, leanchecker.stdout, leanchecker.stderr, the four hash seals, stream.json, roots.log and regression.log. For intentionally invalid inputs see NEGATIVE_CONTROL_TESTS.md.
