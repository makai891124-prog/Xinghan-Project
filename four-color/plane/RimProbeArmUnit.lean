import RimProbeArmPoles

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K I : Type} [CommRing K] [IsDomain K]
variable {s : I → I}

def gapThree (k : ℕ) := (3-k%3)%3

theorem gapThree.join (k : ℕ) (h : 0 < k) :
    gapThree k ≤ 2 ∧ tripleHit (k + gapThree k) ∧ k + gapThree k = 3*((k+2)/3) := by
  unfold tripleHit gapThree
  omega

variable [Fintype I]

theorem beltAssembly.unit (b : Hue ≃ K) (s : I → I) (onto : Surjective s)
    (h : 0 < Fintype.card I) :
    fieldMoment (beltAssembly s) (legalPanel (beltAssembly s))
      (sideMark (gapThree (Fintype.card I))) b = 1 := by
  obtain ⟨u,v,_⟩ := gapThree.join _ h
  rw [beltAssembly.poles b s onto,huePower.dual b _ _ u,huePower.hit,ite_eq_left v]

lemma sideMark.count (d : ℕ) :
    (∑ v : Patched (Belt I) I, sideMark d v) = Fintype.card I + 3 + d := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑ x : Belt I, pegMark d x) + (∑ _ : I, ∑ y, atSide y) = _
  rw [Fintype.sum_sum_type,show (Finset.univ : Finset Bool) = {false,true} by decide]
  simp [pegMark,atSide]
  omega

omit [Fintype I] in
lemma sideMark.small (d : ℕ) (h : d ≤ 2) (v : Patched (Belt I) I) :
    sideMark d v ≤ 3 := by
  rcases v with (b|u) | ⟨i,t⟩
  · cases b <;> simp [sideMark,pegMark]
    omega
  · simp [sideMark,pegMark]
  simp [sideMark,atSide]
  split <;> omega
end Frontier

end Xinghan.Plane
