import RimProbeTreeSides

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


lemma rotorAt.no_pause (r : rotorAt (fromTick B n) a) (u : a ≠ x) (i : Fin 5) :
    ¬rests x B (n+(2*i.val+3)) := by
  intro j
  have k := j _ u
  have y := r.odd_ten i.val
  simp only [fromTick,←Nat.add_assoc] at k y
  tauto

lemma odd_pass_slots (n : ℕ) :
    Function.Injective (fun i : Fin 5 => loopTick (n+(2*i.val+3))) := by
  intro i j e
  have t := congrArg Fin.val e
  simp only [loopTick] at t
  apply Fin.ext
  omega

variable [Fintype V]

theorem FullFan.pass_sum

    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (r : rotorAt (fromTick B n) a) (u : a ≠ x) :
    stepMass (nearSet S x a (fromTick B n)) (farSet S x a (fromTick B n))
      ≤ transferCount R x S B + 5 := by
  let f (i : Fin 5) := (nearSet S x a (fromTick B n) i).card +
    (farSet S x a (fromTick B n) i).card
  let g (t : Time) := (passingArcs R x S B t.val).card
  let l (i : Fin 5) := loopTick (n+(2*i.val+3))
  have e (i : Fin 5) : 2*f i ≤ g (l i)+2 :=
    (Nat.mul_le_mul_left 2 (nearSet.bound S x a B n i)).trans
      (h.pass_cost z k c d b (r.no_pause u i))
  have o := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => e i)
  have j : (∑ i, g (l i)) ≤ (∑ t, g t) :=
    wheel_count_le l (odd_pass_slots n) (fun _ => Finset.mem_univ _) (fun _ => le_rfl)
  have w : (∑ i, (g (l i)+2)) = (∑ i, g (l i))+10 := by
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rfl
  rw [←Finset.mul_sum,w] at o
  change (∑ i, f i) ≤ directedAcross R x S B / 2 + 5
  rw [←passingArcs.total]
  change (∑ i, f i) ≤ (∑ t, g t) / 2 + 5
  omega
end Frontier

end Xinghan.Plane
