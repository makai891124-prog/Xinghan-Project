import RimProbeEvenKernel

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

variable [Fintype V]

omit [Fintype V] in
def cutSign (E : Finset (V × V)) (z : V → Bool) : ℤ :=
  if Even (shadeCount E z) then 1 else -1

omit [Fintype V] in
lemma cutSign.mix (E : Finset (V × V)) (x z : V → Bool) :
    cutSign E (shadeMix x z) = cutSign E x * cutSign E z := by
  unfold cutSign
  by_cases a : Even (shadeCount E x) <;> by_cases b : Even (shadeCount E z) <;> simp [shadeCount.parity,a,b]

lemma fixedRows.mix (p : y ∈ fixedRows E x) (q : z ∈ fixedRows E x) :
    shadeMix y z ∈ fixedRows E x := by
  rw [fixedRows.mem]
  rw [←Finset.not_nonempty_iff_eq_empty]
  rintro ⟨i,k⟩
  obtain ⟨a,b,c⟩ := interiorCut.mem.mp k
  have d : y i.1 = y i.2 := by
    by_contra u
    have v : i ∈ interiorCut E x y := interiorCut.mem.mpr ⟨a,b,u⟩
    simp [fixedRows.mem.mp p] at v
  have f : z i.1 = z i.2 := by
    by_contra u
    have v : i ∈ interiorCut E x z := interiorCut.mem.mpr ⟨a,b,u⟩
    simp [fixedRows.mem.mp q] at v
  exact c (by simp [shadeMix,d,f])

def switchSum (E : Finset (V × V)) (x : V → Bool) : ℤ :=
  ∑ z ∈ fixedRows E x, cutSign E z

theorem switchSum.vanish (q : z ∈ fixedRows E x) (m : ¬Even (shadeCount E z)) :
    switchSum E x = 0 := by
  have p : switchSum E x = -switchSum E x := by
    unfold switchSum
    rw [←Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun w _ => shadeMix w z) (fun w k => fixedRows.mix k q)
      (fun _ _ _ _ k => (shadeMix.cancel _ _ _).mp k)
      (fun w k => ⟨_,fixedRows.mix k q,shadeMix.double z w⟩) ?_
    intro w _
    rw [cutSign.mix,show cutSign E z = -1 from ite_eq_right m]
    ring
  omega

end Frontier

end Xinghan.Plane
