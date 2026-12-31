import RimProbeWallTint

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

def loneChoice (E : Finset (V × V)) (z x : V → Bool) : Prop :=
  ∃ e, interiorCut E x z = {e} ∧ cutRepair E x e

omit [Fintype V] in
lemma loneChoice.flip (g : loneChoice E z x) :
    ∃ y, edgeLegal E (shadeHue x y) := by
  obtain ⟨_,k,r⟩ := g
  exact r.finish.mpr ⟨z,k⟩

lemma wallErrors.count (E : Finset (V × V)) (z x : V → Bool) :
    wallVote E z x * (wallErrors E z x).card =
      if loneChoice E z x then (fixedRows E x).card else 0 := by
  by_cases k : loneGap E z x
  · obtain ⟨a,h⟩ := Finset.card_eq_one.mp k
    rw [wallVote,ite_eq_left k,one_mul,wallErrors.single h]
    by_cases q : cutRepair E x a
    · rw [ite_eq_left (show loneChoice E z x from ⟨a,h,q⟩)]
      obtain ⟨y,j⟩ := q
      exact missedOnly.card (missedOnly.mem.mpr j)
    have l : ¬loneChoice E z x := by
      rintro ⟨e,i,v⟩
      have t := Finset.singleton_inj.mp (h.symm.trans i)
      exact q (t.symm ▸ v)
    rw [ite_eq_right l,Finset.card_eq_zero]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun y j => q ⟨y,missedOnly.mem.mp j⟩
  have l : ¬loneChoice E z x := by
    rintro ⟨e,i,_⟩
    exact k (by rw [loneGap,i,Finset.card_singleton])
  rw [ite_eq_right l,wallVote,ite_eq_right k,zero_mul]

end Frontier

end Xinghan.Plane
