import SectorSignal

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

lemma linear_pair (h : linearBit B) (k : linearBit C) :
    linearBit (fun g => B g + C g) := by
  intro f g
  dsimp only
  rw [h f g,k f g,add_add_add_comm]

lemma lift_pair_le : ∀ i j : Fin 2, liftTwo (i+j) ≤ liftTwo i + liftTwo j := by
  decide

variable [Fintype V]

theorem test_count (h : linearBit B) (E J : Finset (V × V)) :
    testSum E J B =
    2 * (((withEqualities E J).filter (fun f => B (readFirst f) ≠ 0)).card : ℤ) := by
  rw [test_formula h,←Finset.sum_boole,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro f _
  by_cases t : B (readFirst f) = 0 <;> simp [liftTwo,t]

theorem test_nonnegative (h : linearBit B) (E J : Finset (V × V)) :
    0 ≤ testSum E J B := by
  rw [test_count h]
  omega

theorem zero_test_iff (h : linearBit B) (E J : Finset (V × V)) :
    testSum E J B = 0 ↔ ∀ f, unlike E f → joined J f → B (readFirst f) = 0 := by
  rw [test_count h]
  let L := (withEqualities E J).filter (fun f => B (readFirst f) ≠ 0)
  have r : (2 * (L.card : ℤ) = 0) ↔ L = ∅ := by
    rw [←Finset.card_eq_zero]
    omega
  rw [r,Finset.eq_empty_iff_forall_notMem]
  simp only [L,withEqualities,validRows,Finset.mem_filter,Finset.mem_univ,true_and,
    not_and,not_not,and_imp]

theorem test_triangle (h : linearBit B) (k : linearBit C) (E J : Finset (V × V)) :
    testSum E J (fun g => B g + C g) ≤ testSum E J B + testSum E J C := by
  rw [test_formula (linear_pair h k),test_formula h,test_formula k,
    ←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => lift_pair_le _ _)

end Xinghan.Plane
