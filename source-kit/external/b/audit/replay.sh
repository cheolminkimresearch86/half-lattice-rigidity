#!/usr/bin/env bash
set -euo pipefail
audit="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$audit/../../.." && pwd)"
source "$root/runtime/env-4.36.sh"
cd "$audit/../dirichlet-simple-zeros"
test "$(git rev-parse HEAD)" = 1e8621ea3dfd6de2f103681c368395cca5504579
lake build SelectedAnalysis.W2Mertens SelectedAnalysis.W2PrimeWords SelectedAnalysis.W2GaussianMoments SelectedAnalysis.W5FormulaEnd
lake env lean "$audit/BPrime.lean"
lake env lean "$audit/BFamily.lean"
lake env lean "$audit/BFormula.lean"
cd "$audit/../ep1-upper-bound"
test "$(git rev-parse HEAD)" = ad04520bb8a70795c480197c07c9dd8fd3c363bd
lake build EP1UpperPublic
lake env lean "$audit/EP1Fourier.lean"
lake build Solution
lake env lean "$audit/EP1.lean"
