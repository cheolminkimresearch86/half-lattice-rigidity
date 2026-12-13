# Half-Lattice Rigidity and a Stability Criterion for the Zeros of the Riemann Zeta Function

Cheolmin Kim · 12 December 2026 · v1.0.1

Read manuscript.pdf (26 pages) first. The separate supplementary_material.pdf (16 pages) gives the rational tensor modulus in Theorem S1 and the uniform computable height in Theorem S2. The natural height depends on positive rational ε alone. The arithmetic assertions retain RH. The density-one conclusion also requires the consecutive-gap hypothesis. No evaluation of a giant valid height is needed.

## Files and reproduction

The paper and supplement each have a self-contained TeX source. The main article uses references.bib and the standard abbrv BibTeX style. The generated manuscript.bbl is included. The supplement refers to the main article. There are no external figures, private URLs or remote LaTeX includes.

Check the archive's SHA-256 against the delivery record. In a new extraction check the enclosed files with the first command. Run the remaining commands on a disposable copy since compilation regenerates auxiliary files.

~~~bash
sha256sum --quiet -c SHA256SUMS
bash build.sh
python3 pdf_check.py
~~~

Use a TeX Live installation with pdfLaTeX, BibTeX, Latin Modern, AMS, mathtools, geometry, hyperref, microtype, needspace and booktabs. Bash is required for build.sh. The last command is an optional PDF inspection script using Python 3 and PyMuPDF. It renders every page, checks margins, counters, fonts, links, citations and label use. Human-readable page measurements and final typesetter logs are under typesetting/. The production build used pdfTeX 1.40.26 and BibTeX 0.99d. Package versions, file paths and PDF identifiers can change byte-level results. No shell-escape option or external image generator is needed.

## Relation to the verification archive

The companion RH_Work2_W18R_Publication_Verification_v1.0.1_20261212.zip contains an identical copy of this release directory and links its statements to Lean declarations. The historical W17 project, warning inventory and checks are there. The supplement records sufficient bounds, without a claim of optimal constants. This is a privately prepared candidate. No journal acceptance, third-party reproduction or public deposit is implied.
