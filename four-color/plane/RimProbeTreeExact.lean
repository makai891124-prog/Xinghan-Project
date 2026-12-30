import RimProbeTreeTick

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


lemma lostTwo.pair_exact (S : Finset V) (l : fixedHue x f g q1) (r : fixedHue x f g q3) :
    (lostTwo (S.erase x) f g).card + (lostTwo (S.erase x) g f).card =
      (recolouredSet S x f g).card := by
  refine Nat.le_antisymm (lostTwo.pair_bound _ _ _ _) ?_
  apply Nat.le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro a t
  obtain ⟨e,u,v⟩ := recolouredSet.mem.mp t
  have y := Finset.mem_erase.mpr ⟨e,u⟩
  apply Finset.mem_union.mpr
  rcases colour_exchange _ _ (l a e) (r a e) v with m|m
  · exact .inr (Finset.mem_filter.mpr ⟨y,m.2,v ∘ (fun i => i.trans m.2.symm)⟩)
  exact .inl (Finset.mem_filter.mpr ⟨y,m.1,fun i => v (m.1.trans i.symm)⟩)

variable [Fintype V]

theorem FullFan.pass_tree

    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (u : ¬rests x B n) :
    let U := recolouredSet S x (B n) (B (n+10))
    edgeEnds R U + 2 = 2*U.card ∧
      (passingArcs R x S B n).card + 2 = 2*U.card := by
  have v := h.pass_cost z k c d b u
  rw [passingArcs.normal (h.twenty z k d b)] at v
  have o := h.pass_upper z k c d b u
  have t := Finset.card_le_card (passingArcs.moved (S:=S) (n:=n) b.mark_run)
  rw [netArcs.book] at t
  constructor <;> omega
end Frontier

end Xinghan.Plane
