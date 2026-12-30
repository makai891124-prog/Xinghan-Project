import FrozenTriple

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

/-- The two entries on each specified pair are equal. -/
def joined (H : Finset (V × V)) (f : V → Hue) := ∀ e ∈ H, f e.1 = f e.2

def unlike (E : Finset (V × V)) (f : V → Hue) := ∀ e ∈ E, f e.1 ≠ f e.2

lemma one_inclusion (E : Finset (V × V)) (f : V → Hue) :
    (if unlike E f then (1 : Digit) else 0) =
      ∑ H ∈ E.powerset, if joined H f then (-1 : Digit) ^ H.card else 0 := by
  let k := fun (e : V × V) => if f e.1 = f e.2 then (-1 : Digit) else 0
  trans ∏ e ∈ E, (1 + k e)
  · unfold unlike
    have q : (∏ e ∈ E, if f e.1 ≠ f e.2 then (1 : Digit) else 0) =
        ∏ e ∈ E, (1 + k e) := by
      apply Finset.prod_congr rfl
      intro e _
      by_cases d : f e.1 = f e.2
      · simp [k,d]
      · simp [k,d]
    rw [← q,Finset.prod_boole]
    split <;> rfl
  · rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro H _
    unfold k joined
    rw [Finset.prod_ite_zero,Finset.prod_const]
    split <;> rfl

theorem inclusion_counts (E : Finset (V × V)) (U : Tables V) :
    ((U.filter (unlike E)).card : Digit) =
      ∑ H ∈ E.powerset, (-1 : Digit) ^ H.card * ((U.filter (joined H)).card : Digit) := by
  have l (Q : (V → Hue) → Prop) :
      ((U.filter Q).card : Digit) = ∑ f ∈ U, if Q f then (1 : Digit) else 0 := by
    rw [←Finset.sum_filter]
    simp
  rw [l,Finset.sum_congr (g:=fun f =>
    ∑ H ∈ E.powerset, if joined H f then (-1 : Digit) ^ H.card else 0)
    rfl (fun f _ => one_inclusion E f),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  rw [l,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  split <;> simp

end Xinghan.Plane
