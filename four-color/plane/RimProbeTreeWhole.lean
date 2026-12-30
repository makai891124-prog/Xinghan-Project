import RimProbeTreeSlots

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}
variable {N m j : ℕ} {i : Fin 5}

variable {E : V → V → Prop} {F : V → Prop} {A D : Finset V}
variable {P : V × V → Prop}


variable [Fintype V]

theorem FullFan.pass_identity

    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (r : rotorAt (fromTick B n) a) (u : a ≠ x) :
    stepMass (nearSet S x a (fromTick B n)) (farSet S x a (fromTick B n)) =
      transferCount R x S B + 5 := by
  let f (i : Fin 5) := (nearSet S x a (fromTick B n) i).card +
    (farSet S x a (fromTick B n) i).card
  let g (i : Fin 5) := (passingArcs R x S B (n+(2*i.val+3))).card
  have e (i : Fin 5) : g i + 2 = 2*f i := by
    have y := r.no_pause u i
    obtain ⟨v,w⟩ := h.move_sides z k c d b y
    have j := lostTwo.pair_exact S v w
    have p := (h.pass_tree z k c d b y).2
    rw [←j] at p
    unfold g f
    simp only [nearSet,farSet,fromTick,←Nat.add_assoc] at p ⊢
    split
    · exact p
    rw [Nat.add_comm (lostTwo _ _ _).card]
    exact p
  have y : (∑ i, (g i + 2)) = ∑ i, 2*f i := Finset.sum_congr rfl (fun i _ => e i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,←Finset.mul_sum] at y
  have t : ∑ i, g i = directedAcross R x S B := h.pass_slots z k c d b r u
  change (∑ i, f i) = directedAcross R x S B / 2 + 5
  omega
end Frontier

end Xinghan.Plane
