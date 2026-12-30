import JoinMass
import JoinOddPart

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}

open Fin.CommRing
variable {f g u v a₁ b₁ : D → Bit} {x y : D}

variable [Fintype D]

variable {U : Set (Site G)}


theorem budget (h : G.PlainCubic) (U : Set (Site G)) :
    3 * U.ncard = borderSize G U + 2 * (∑ x, paired G U x) := by
  have e : ∑ x, paired G U (G.edge x) = ∑ x, paired G U x := by
    apply Fintype.sum_bijective G.edge
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨G.edgeI,rfl⟩)
    exact fun _ => rfl
  rw [←total_mass h.cubic,mass,borderSize,two_mul]
  simp only [pair_split h.plain U,Finset.sum_add_distrib,e]

theorem no_single_exit (h : G.PlainCubic) {u : D → Fifth} (r : Flow5 G u)
    (U : Set (Site G)) : borderSize G U ≠ 1 := by
  intro m
  rw [borderSize,Finset.sum_boole,Nat.cast_id] at m
  obtain ⟨x,e⟩ := Finset.card_eq_one.mp m
  have k := five_cut h r U (u x)
  rw [← Finset.sum_filter,e,Finset.sum_singleton] at k
  have d : ∀ a : Fifth, a ≠ 0 → intensity a a = 2 := by decide
  rw [d _ (r.active x)] at k
  omega

theorem three_out (h : G.PlainCubic) {u : D → Fifth} (r : Flow5 G u)
    (p : Odd U.ncard) : 3 ≤ borderSize G U := by
  have a := no_single_exit h r U
  have b := budget h U
  rw [Nat.odd_iff] at p
  omega

theorem even_sites (h : G.PlainCubic) : Fintype.card (Site G) % 2 = 0 := by
  have b := budget h Set.univ
  have c : borderSize G Set.univ = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right (fun e => e.2 (Set.mem_univ (site G (G.edge x))))
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,c] at b
  omega

end Pairing

end Xinghan.Plane
