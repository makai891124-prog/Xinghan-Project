import FreePathCosts
import CountTest

/-! Endpoint coverage charged after a whole history. The summands use actual
coset counts of the composed integral endomorphisms. -/
open Seventh Seventh.Turn Seventh.Path Sixth.Response Fourth
noncomputable section
namespace Eighth.Choice
open Eighth.Reserve

def expected (T : Op) (m : ℤ) (p : ℝ) (n : ℕ) :=
  ∑ a : Word n, fullWeight p p n a * (count (compose (plus T m) (minus T m) n a.1 a.2) : ℝ)

def row (A B p : ℝ) (n : ℕ) (b : Bool) : ℝ :=
  ∑ u : Tail n, weight p p n b u * cost A B n b u

def total (A B p : ℝ) (n : ℕ) := (row A B p n true + row A B p n false)/2
def gap (A B p : ℝ) (n : ℕ) := (row A B p n true - row A B p n false)/2

theorem expected_eq (T : Op) (m : ℤ) (p : ℝ) (n : ℕ) :
    expected T m p n = total (count (plus T m)) (count (minus T m)) p n := by
  rw [expected,Fintype.sum_prod_type,Fintype.sum_bool,total]
  simp only [fullWeight,← cost_eq_count,mul_assoc,← Finset.mul_sum,row]
  ring

private theorem split (n : ℕ) (f : Tail (n+1) → ℝ) :
    ∑ u, f u =
      (∑ u : Tail n, f (Fin.cons true u)) + (∑ u : Tail n, f (Fin.cons false u)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

private theorem row_step (A B p : ℝ) (n : ℕ) (b : Bool) :
    row A B p (n+1) b =
      one A B b *
        (transition p p b true * row A B p n true +
         transition p p b false * row A B p n false) := by
  unfold row
  rw [split]
  simp only [weight,cost,Fin.cons_zero,Fin.tail_cons]
  rw [mul_add]
  congr 1 <;> simp only [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem total_zero (M a p : ℝ) : total (M+a) (M-a) p 0 = M := by
  simp [total,row,weight,cost,one]

theorem gap_zero (M a p : ℝ) : gap (M+a) (M-a) p 0 = a := by
  simp [gap,row,weight,cost,one]

theorem total_step (M a p : ℝ) (n : ℕ) :
    total (M+a) (M-a) p (n+1) = M*total (M+a) (M-a) p n +
       a*(2*p-1)*gap (M+a) (M-a) p n := by
  simp [total,gap,row_step,one,transition]
  ring

theorem gap_step (M a p : ℝ) (n : ℕ) :
    gap (M+a) (M-a) p (n+1) = a*total (M+a) (M-a) p n +
       M*(2*p-1)*gap (M+a) (M-a) p n := by
  simp [total,gap,row_step,one,transition]
  ring

theorem baseline (M p : ℝ) (n : ℕ) : total M M p n = M^(n+1) := by
  induction n with
  | zero => simpa using total_zero M 0 p
  | succ n ih =>
    rw [pow_succ' M (n+1),← ih]
    simpa using total_step M 0 p n

end Eighth.Choice
