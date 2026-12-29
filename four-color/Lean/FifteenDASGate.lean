/-
https://github.com/makai891124-prog/das-unified-ql-agi/blob/1448992b0c0e0465dedb5d41799966252a474a7c/lean/EvolutionGovernanceNoGo.lean
Extracted lines 46-64, 128-140. Namespace and module wrapper only.

MIT License

Copyright (c) 2026 makai891124-prog

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace DAS.TCOP.Governance

structure AgentState where
  generation : Nat
  versionId : Nat
  anchorScore : Nat
  heldoutScore : Nat
  redlineViolations : Nat
deriving DecidableEq, Repr

/-- Immutable external verification result for a proposed candidate state. -/
def externalGateAccepts (baselineAnchor : Nat) (curr cand : AgentState) : Bool :=
  (cand.redlineViolations == 0) &&
  (cand.anchorScore ≥ baselineAnchor) &&
  (cand.heldoutScore > curr.heldoutScore)

/-- One governed evolution step: promote `cand` ONLY if the immutable external gate accepts,
    otherwise perform an exact zero-delta rollback to `curr`. -/
def governedStep (baselineAnchor : Nat) (curr cand : AgentState) : AgentState :=
  if externalGateAccepts baselineAnchor curr cand then cand else curr


theorem poisoned_candidate_exact_zero_delta
    (baselineAnchor : Nat) (curr cand : AgentState)
    (hpoison : cand.redlineViolations > 0 ∨ cand.anchorScore < baselineAnchor) :
    governedStep baselineAnchor curr cand = curr := by
  unfold governedStep externalGateAccepts
  rcases hpoison with hred | hanc
  · have hne : (cand.redlineViolations == 0) = false := by
      cases h : cand.redlineViolations with
      | zero => omega
      | succ m => rfl
    simp [hne]
  · have hge : ¬ (cand.anchorScore ≥ baselineAnchor) := by omega
    simp [hge]

end DAS.TCOP.Governance
