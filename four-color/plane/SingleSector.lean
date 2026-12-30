import TestTriangle

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}
open Fin.CommRing
variable {E H : Finset (V × V)}

variable {B C : (V → Fin 2) → Fin 2} {g : V → Fin 2} {J : Finset (V × V)}

variable {I : Type}
theorem linear_total (h : linearBit B) (g : I → V → Fin 2) (s : Finset I) :
    B (fun j => ∑ i ∈ s, g i j) = ∑ i ∈ s, B (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero_test h
  | @insert i s m ih =>
    simp only [Finset.sum_insert m]
    rw [h (g i) (fun j => ∑ i ∈ s, g i j), ih]

def inSector (H : Finset (V × V)) (c : Sector H) (j : V) : Fin 2 :=
  if sectorAt H j = c then 1 else 0

lemma member_bit (H : Finset (V × V)) (c : Sector H) : onBlocks H (inSector H c) := by
  intro j k e
  have t : sectorAt H j = sectorAt H k := Quotient.sound e
  simp only [inSector,t]

variable [Fintype V]

theorem visible_single (h : linearBit B) (H : Finset (V × V)) :
    visibleBit H B ↔ ∃ c : Sector H, B (inSector H c) ≠ 0 := by
  constructor
  · rintro ⟨g,e,d⟩
    let _ := Fintype.ofFinite (Sector H)
    let a : Sector H → Fin 2 := Quotient.lift g (fun _ _ w => e w)
    let T := Finset.univ.filter fun c => a c ≠ 0
    have expand : g = fun j => ∑ c ∈ T, inSector H c j := by
      funext j
      by_cases w : g j = 0
      · rw [w]
        symm
        apply Finset.sum_eq_zero
        intro c t
        refine ite_eq_right ?_
        intro q
        subst c
        exact (Finset.mem_filter.mp t).2 w
      · rw [Finset.sum_eq_single_of_mem (sectorAt H j)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w⟩)]
        · exact (show g j = 1 from (show ∀ u : Fin 2, u ≠ 0 → u = 1 by decide) _ w).trans
            (ite_eq_left (rfl : sectorAt H j = sectorAt H j)).symm
        · intro k _ ne
          exact ite_eq_right ne.symm
    rw [expand,linear_total h (inSector H)] at d
    obtain ⟨c,_,q⟩ := Finset.exists_ne_zero_of_sum_ne_zero d
    exact ⟨c,q⟩
  · rintro ⟨c,p⟩
    exact ⟨_,member_bit _ _,p⟩

end Xinghan.Plane
