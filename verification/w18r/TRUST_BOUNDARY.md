# What the evidence establishes

The proof objects inhabit Lean's logical system. The project's allowed logical basis is propext, Classical.choice and Quot.sound. RH and the stated gap condition are parameters of the affected mathematical implications. The claim depends on the typed definitions, including the representation of an occurrence, the two endpoints of every counting window and the Fourier restriction. The independent targets reduce the risk of overlooking a change in a formal statement. They cannot certify translation from English. The mathematical review addresses that separate question.

## Specific diagnostics

1. W15 printed “Unable to print axioms” once. The reproduction on 78,821 checked declarations reported no typechecker errors, one pretty-printer error and exit 0. Without a destination the printing request could not be fulfilled. W16 retained the checker and the hard policy for undeclared axioms and set both printer flags below. See baseline/NANODA_WARNING_RESOLUTION.md. In W17 evidence/run/logs/nanoda.stdout actually lists the three axiom signatures and reports 79,025 checked declarations with no errors. The W15 printing warning did not recur.
2. The W17 miniature tests replaced a proof, changed its conclusion, and omitted a dependency. The malformed streams did not pass. Nanoda panicked with status 101 in all three cases. The status demonstrates failure to accept those fixtures. It is not a normal structured mathematical diagnosis. A rejected allowlist separately exercised Nanoda's hard-error path. The controls never altered the production export.
3. Con-Ron in verified mode wrote the following line to standard error.

        con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)

   The checker generated the block in memory. Its stdout records acceptance of 76,618 declarations and its exit was 0. Do not add 30 or either checker's count to another implementation's total.
4. The positive comparator probe stopped before comparison with “bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted”. Security settings were retained. There is no comparator acceptance. The formal bridge proofs and their W17 closure checks constitute the separate successful route. A discovery invocation of leanchecker --help crashed outside the fixture suite. Its supported --from-export invocation on the project succeeded. See NEGATIVE_CONTROL_TESTS.md.
5. There were 1,100 project compilation warnings. The 55 potentially semantic cases are reviewed in warnings/SEMANTIC_REVIEW.csv. None of these messages is the earlier Nanoda printer problem. No warning was suppressed to obtain a verdict.

## Checker settings and shared trust

The effective Nanoda JSON policy includes

~~~json
{
  "pp_to_stdout": true,
  "print_axioms": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true
}
~~~

The actual configuration also contains the stream path and native literal options. Its absolute path is historical. A rebuild generates a new path. W17 fed the same export to leanchecker, Nanoda and Con-Ron. Distinct implementations reduce single-checker risk. They still share data selection, serialization, declaration naming and aspects of the mathematical representation. Root and edge comparisons constrain omissions. The unexported project declarations have native replay coverage only.

The Linux release, pinned Mathlib packages and other upstream artifacts, executable loader, filesystem, compiler, runtime, hardware and integrity tools remain in the engineering trust boundary. In particular, the reference program eliminates the tagged array traversal found in the original IR. Generated _unsafe_rec auxiliaries and external primitives remain compiler and runtime considerations. Neither program correctness in Lean nor execution on small examples formally verifies those implementations. The audit scripts and family classifications are inspectable, fallible engineering evidence. No external referee or independent research group has been credited with a reproduction.

## Review boundary in v1.0.1

The paper proof was expanded. No new kernel claim attaches to its English paragraphs. Program equality is a statement about Lean definitions. Safe execution avoids the identified optimized fold and still relies on the compiler, runtime, arithmetic primitives and hardware. Export coverage depends on faithful extraction and shared parsing assumptions. Mathematical conclusions use RH where stated. The density result also uses the gap premise. Neither assumption occurs as a new global axiom.

The repository anchors in supplement §8 are Nanoda 0.4.17, ammkrn/nanoda_lib at 4c544ed4099c8227f07d5de77ad1e69fb0740a27, and Con-Ron 0.1.0, leanprover/con-ron at cb54c9a4e5f604a678b0230f96b8358b9fd73c82. The archived runs use the pinned Lean release binaries. A fresh build of the checker binaries from those repositories is not asserted.
