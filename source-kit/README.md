# Lean module port for the registration branch

Use the [root project](../README.md) for the comparison. The project draws its
sources from this directory. Legacy sources now use Lean modules and public
imports. The two signed-zero equivalence files expose supporting declarations
needed by their transparent definitions. The upstream notice wrappers are kept
alongside compilable source files. The project uses the root Lake configuration
and manifest. The historical audit scripts and documentation refer to the
archived layout.

For the unmodified source, reconstruct the original distribution with
`python3 assemble_release.py --extract release-v1.0.1` at repository root,
then run `python3 scripts/restore_release.py ../work2-restored` inside the
extracted directory. See [license scope](../LICENSING_SCOPE.md),
[notices](../verification/w18r/PORT_NOTICES.tsv) and
[original verification scope](../VERIFICATION.md).
