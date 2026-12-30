import RimProbeFieldMap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Polynomial
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {a b c d : Polynomial K}


variable {I : Type} {F : I → Polynomial K} {D : Finset I} {n : ℕ}
variable {H : Hue → Polynomial K}

def fromTo (z y : Hue → K) (i : Hue) : Polynomial K :=
  C (y i - z i) * Polynomial.X + C (z i)

omit [IsDomain K] in
lemma fromTo.left (z y : Hue → K) : evalRingHom (0 : K) ∘ fromTo z y = z := by
  funext i
  simp [fromTo,Polynomial.coe_evalRingHom]

omit [IsDomain K] in
lemma fromTo.right (z y : Hue → K) : evalRingHom (1 : K) ∘ fromTo z y = y := by
  funext i
  simp [fromTo,Polynomial.coe_evalRingHom]

omit [IsDomain K] in
lemma fromTo.line (z y : Hue → K) (e : Hue × Hue) :
    hueDiff (fromTo z y) e =
      C (hueDiff y e - hueDiff z e)*Polynomial.X+C (hueDiff z e) := by
  simp only [hueDiff,fromTo,map_sub]
  ring

structure independentSlopes (z y : Hue → K) : Prop where
  different : ∀ e ∈ huePairs, hueDiff y e ≠ hueDiff z e
  distinct : ∀ e ∈ huePairs, ∀ w ∈ huePairs, e ≠ w →
    hueDiff z w * hueDiff y e ≠ hueDiff z e * hueDiff y w

lemma fromTo.lines {y : Hue → K} (t : independentSlopes z y) : splitLines (fromTo z y) := by
  refine ⟨?_,?_,?_⟩
  · intro a
    unfold fromTo
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by simp)) (by simp)
  · intro e r
    rw [fromTo.line,natDegree_linear (sub_ne_zero.mpr (t.different _ r))]
  intro e r w s d
  refine ⟨hueDiff z w * hueDiff y e - hueDiff z e * hueDiff y w,sub_ne_zero.mpr (t.distinct _ r _ s d),
    -C (hueDiff y w - hueDiff z w),C (hueDiff y e - hueDiff z e),?_⟩
  rw [fromTo.line,fromTo.line]
  simp only [map_sub,map_mul]
  ring
end Frontier

end Xinghan.Plane
