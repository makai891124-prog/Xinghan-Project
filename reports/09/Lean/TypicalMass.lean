import MarkovPaths

/-! A signed-count second moment estimate for the actual transition weights.
The path consists of its initial sign and n further signs. -/
open Seventh.Path Filter Topology
noncomputable section
namespace Ninth.Typical

def plus : (n : ℕ) → Bool → Tail n → ℕ
  | 0, b, _ => if b then 1 else 0
  | n+1, b, u => (if b then 1 else 0) + plus n (u 0) (Fin.tail u)

def count {n : ℕ} (a : Word n) := plus n a.1 a.2

theorem count_le {n : ℕ} (a : Word n) : count a ≤ n+1 := by
  have aux (k : ℕ) (b : Bool) (u : Tail k) : plus k b u ≤ k+1 := by
    induction k generalizing b with
    | zero => cases b <;> simp [plus]
    | succ k ih =>
      rw [plus]
      have := ih (u 0) (Fin.tail u)
      split <;> omega
  exact aux n _ _

def dev (n : ℕ) (b : Bool) (u : Tail n) := 2*(plus n b u : ℝ)-((n:ℝ)+1)

def sgn (b : Bool) : ℝ := if b then 1 else -1

private theorem step (n : ℕ) (b : Bool) (u : Tail (n+1)) :
    dev (n+1) b u = sgn b + dev n (u 0) (Fin.tail u) := by
  cases b <;> simp [dev,sgn,plus] <;> ring

def moment (p : ℝ) (n : ℕ) (b : Bool) (k : ℕ) :=
  ∑ u, weight p p n b u * dev n b u ^ k

private theorem split (n : ℕ) (f : Tail (n+1) → ℝ) :
    ∑ u, f u =
      (∑ u : Tail n, f (Fin.cons true u)) + (∑ u : Tail n, f (Fin.cons false u)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

private theorem first (p : ℝ) (n : ℕ) (b : Bool) :
    moment p (n+1) b 1 = sgn b + transition p p b true * moment p n true 1 +
      transition p p b false * moment p n false 1 := by
  unfold moment
  simp only [pow_one,step,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,weight_mass,one_mul]
  rw [split,add_assoc]
  simp only [weight,Fin.cons_zero,Fin.tail_cons,mul_assoc,← Finset.mul_sum]

private theorem second (p : ℝ) (n : ℕ) (b : Bool) :
    moment p (n+1) b 2 = 1 + 2*sgn b*(moment p (n+1) b 1 - sgn b) +
       (transition p p b true * moment p n true 2 + transition p p b false * moment p n false 2) := by
  have s (x : ℝ) : (sgn b+x)^2 = 1 + 2*sgn b*x + x^2 := by
    cases b <;> simp [sgn] <;> ring
  unfold moment
  simp only [pow_one,step,s,mul_add,mul_one,Finset.sum_add_distrib,← Finset.sum_mul,weight_mass,
    one_mul,add_sub_cancel_left]
  congr 1
  · simp only [mul_left_comm (weight _ _ _ _ _) (2*sgn b), Finset.mul_sum]
  · rw [split]
    simp only [weight,Fin.cons_zero,Fin.tail_cons,mul_assoc,← Finset.mul_sum]

def bound (p : ℝ) := 1 / (1 - |2*p-1|)
def scale (p : ℝ) := 3 + 2 * bound p

variable {p : ℝ}

theorem bound_ge (hp : 0 < p) (hP : p < 1) : 1 ≤ bound p := by
  have h : |2*p-1| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  exact (le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith [abs_nonneg (2*p-1)])

private theorem rows (hp : 0 < p) (hP : p < 1) (n : ℕ) :
    moment p n false 1 = - moment p n true 1 ∧
    |moment p n true 1| ≤ bound p ∧
    ∀ b, moment p n b 2 ≤ scale p * ((n:ℝ)+1) := by
  have hg := bound_ge hp hP
  induction n with
  | zero =>
    have e (b : Bool) : moment p 0 b 2 = 1 := by cases b <;> norm_num [moment,dev,plus,weight]
    refine ⟨by norm_num [moment,dev,plus,weight],?_,?_⟩
    · norm_num [moment,dev,plus,weight]; exact hg
    · intro b; rw [e,scale]; push_cast; linarith
  | succ n ih =>
    have r : moment p (n+1) true 1 = 1+(2*p-1)*moment p n true 1 := by
      simp [first,ih.1,sgn,transition]; ring
    have f : moment p (n+1) false 1 = - moment p (n+1) true 1 := by
      rw [r]; simp [first,ih.1,sgn,transition]; ring
    have a : |moment p (n+1) true 1| ≤ bound p := by
      have e : |2*p-1| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
      have j : (1 - |2*p-1|) * bound p = 1 := by
        rw [bound,mul_div_cancel₀ _ (sub_pos.mpr e).ne']
      rw [r]
      apply (abs_add_le _ _).trans
      rw [abs_one,abs_mul]
      linarith [mul_le_mul_of_nonneg_left ih.2.1 (abs_nonneg (2*p-1))]
    refine ⟨f,a,?_⟩
    intro b
    rw [second]
    have h := (le_abs_self _).trans a
    have g (c : Bool) : 0 ≤ transition p p b c := by unfold transition; split_ifs <;> linarith
    have q := add_le_add (mul_le_mul_of_nonneg_left (ih.2.2 true) (g true))
        (mul_le_mul_of_nonneg_left (ih.2.2 false) (g false))
    have e : transition p p b true + transition p p b false = 1 := by cases b <;> simp [transition]
    rw [← add_mul,e,one_mul] at q
    push_cast
    cases b <;> simp only [sgn, Bool.false_eq_true, ite_false, ite_true, f] at * <;>
      unfold scale at * <;> linarith

theorem second_bound (hp : 0 < p) (hP : p < 1) (n : ℕ) :
    ∑ a : Word n, fullWeight p p n a * dev n a.1 a.2 ^ 2 ≤ scale p * ((n:ℝ)+1) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [fullWeight,mul_assoc,← Finset.mul_sum]
  change 1/2 * moment p n true 2 + 1/2 * moment p n false 2 ≤ _
  linarith [(rows hp hP n).2.2 true,(rows hp hP n).2.2 false]

end Ninth.Typical
