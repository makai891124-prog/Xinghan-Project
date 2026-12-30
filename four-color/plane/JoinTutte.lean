import JoinCost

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

variable {B : Finset D} {P : SimpleGraph (Site G)}


theorem sum_cost (h : G.Cubic) (U : Set (Site G)) (B : Finset D) :
    ∑ x, cost G U B x = 3 * U.ncard + 2 * B.card := by
  have a (f : D → ℕ) : ∑ x, f (G.edge x) = ∑ x, f x :=
    Fintype.sum_bijective G.edge
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨G.edgeI,rfl⟩) _ _ (fun _ => rfl)
  have e := a (fun x => if site G x ∈ U then 1 else 0)
  have d := a (fun x => if x ∈ B then 1 else 0)
  have q : ∑ x, (if x ∈ B then 1 else (0:ℕ)) = B.card := by simp
  simp only [cost,Finset.sum_add_distrib]
  rw [e,d,q,←total_mass h U,mass]
  omega

theorem counting (h : G.PlainCubic) {u : D → Fifth} (r : Flow5 G u)
    (U : Set (Site G)) (B : Finset D) :
    3 * Fintype.card (OddPart (steps h.plain B) U) ≤ 3 * U.ncard + 2 * B.card := by
  let I := OddPart (steps h.plain B) U
  calc
    _ = ∑ _A : I, (3:ℕ) := by simp [I,mul_comm]
    _ ≤ ∑ A : I, borderSize G (members A) :=
      Finset.sum_le_sum (fun i _ => three_out h r (members_odd i))
    _ ≤ ∑ x, cost G U B x := by
      unfold borderSize
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun i _ => one_source h.plain U B i)
    _ = _ := sum_cost h.cubic U B

theorem get_simple (h : G.PlainCubic) {u : D → Fifth} (r : Flow5 G u)
    (b : B.card ≤ 2) :
    ∃ N : (steps h.plain B).Subgraph, N.IsPerfectMatching := by
  apply SimpleGraph.tutte.mpr
  intro U d
  change U.ncard < (restNet (steps h.plain B) U).coe.oddComponents.ncard at d
  have p := part_parity (steps h.plain B) U
  have j := Set.ncard_compl_add_ncard U
  rw [Nat.card_eq_fintype_card] at j
  rw [Nat.odd_iff,Nat.odd_iff] at p
  have k := counting h r U B
  have e := even_sites h
  rw [part_count] at p
  rw [show Fintype.card (OddPart (steps h.plain B) U) = (restNet (steps h.plain B) U).coe.oddComponents.ncard from Set.fintypeCard_eq_ncard _] at k
  have gap : (restNet (steps h.plain B) U).coe.oddComponents.ncard = U.ncard + 1 := by omega
  rw [gap] at p
  by_cases t : (Uᶜ).ncard % 2 = 1
  · have z := p.mpr t
    omega
  exact t (p.mp (by omega))

end Pairing

end Xinghan.Plane
