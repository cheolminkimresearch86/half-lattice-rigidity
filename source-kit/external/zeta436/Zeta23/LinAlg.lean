/-
MODIFIED FILE. Work 2 port for Lean 4.36.0. Upstream license and notices retained.
File external/zeta436/Zeta23/LinAlg.lean
Change record provenance/w16/records/ZETA436_PATCH.diff
Submission adaptation. Retain the module header and export the interface where required.
-/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Zeta23.LinAlg.HermitianPosPart
public import Zeta23.LinAlg.Inertia
public import Zeta23.LinAlg.PosIndex
public import Zeta23.LinAlg.RankTrace
public import Zeta23.LinAlg.Sylvester
public import Zeta23.LinAlg.VonNeumann
public import Zeta23.LinAlg.Weyl

@[expose] public section
