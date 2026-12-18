import TypicalMemory
import TypicalGeometry

/-! From actual raw histories to words of prediction errors. A previous raw
sign is available, and each further sign produces one multiplier. -/
open Seventh.Path Eighth.Branch
noncomputable section
namespace Ninth.Typical

def flags (p : ℝ) : (n : ℕ) → Bool → Tail n → Tail n
  | 0, _, _ => fun i => Fin.elim0 i
  | n+1, b, u => Fin.cons (useX p b (u 0)) (flags p n (u 0) (Fin.tail u))

def errors (p : ℝ) {n : ℕ} (a : Word (n+1)) : Word n :=
  (useX p a.1 (a.2 0), flags p n (a.2 0) (Fin.tail a.2))

theorem feedback_word (p : ℝ) (x y : ℂ) {n : ℕ} (a : Word (n+1)) :
    switched p x y (n+1) a.1 a.2 =
      chain x y n (errors p a).1 (errors p a).2 := by
  induction n with
  | zero => simp [switched,errors,chain]
  | succ n ih =>
    have h := ih (a.2 0,Fin.tail a.2)
    simp only [switched,errors,chain,flags,Fin.cons_zero,Fin.tail_cons]
    simpa only [errors,switched] using congrArg
      (fun z => letter x y (useX p a.1 (a.2 0)) * z) h

def ones : (n : ℕ) → Tail n → ℕ
  | 0, _ => 0
  | n+1, u => (if u 0 then 1 else 0) + ones n (Fin.tail u)

theorem ones_eq {n : ℕ} (b : Bool) (u : Tail n) :
    plus n b u = (if b then 1 else 0) + ones n u := by
  induction n generalizing b with
  | zero => rw [plus,ones,add_zero]
  | succ n ih => rw [plus,ih,ones]

theorem flags_count (p : ℝ) {n : ℕ} (a : Word (n+1)) :
    count (errors p a) = ones (n+1) (flags p (n+1) a.1 a.2) := by
  simp only [count,errors,ones_eq,flags,ones,Fin.cons_zero,Fin.tail_cons]

def noise (p : ℝ) (b c : Bool) : ℝ := (if useX p b c then 1 else 0) - err p

def residual (p : ℝ) (n : ℕ) (b : Bool) (u : Tail n) : ℝ :=
  (ones n (flags p n b u) : ℝ) - err p * n

theorem residual_add (p : ℝ) (n : ℕ) (b : Bool) (u : Tail (n+1)) :
    residual p (n+1) b u = noise p b (u 0) + residual p n (u 0) (Fin.tail u) := by
  simp only [residual,noise,flags,ones,Fin.cons_zero,Fin.tail_cons]
  split <;> push_cast <;> ring

theorem one_step_moments (p : ℝ) (b : Bool) :
    transition p p b true * noise p b true + transition p p b false * noise p b false = 0 ∧
    transition p p b true * noise p b true ^ 2 +
      transition p p b false * noise p b false ^ 2 = err p * (1-err p) := by
  by_cases h : 1-p ≤ p
  · cases b <;> simp [transition,noise,useX,guess,h,err] <;> constructor <;> ring
  · cases b <;> simp [transition,noise,useX,guess,h,err,min_eq_left (le_of_not_ge h)] <;>
      constructor <;> ring

private theorem splitRow (n : ℕ) (f : Tail (n+1) → ℝ) :
    ∑ u, f u =
      (∑ u : Tail n, f (Fin.cons true u)) + (∑ u : Tail n, f (Fin.cons false u)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

theorem error_moments (p : ℝ) (n : ℕ) (b : Bool) :
    (∑ u, weight p p n b u * residual p n b u) = 0 ∧
    (∑ u, weight p p n b u * residual p n b u ^ 2) = n * (err p * (1-err p)) := by
  induction n generalizing b with
  | zero => simp [residual,ones]
  | succ n ih =>
    let v := err p * (1-err p)
    have f (c : Bool) :
        (∑ u : Tail n, weight p p (n+1) b (Fin.cons c u) *
          residual p (n+1) b (Fin.cons c u)) = transition p p b c * noise p b c := by
      simp only [weight,residual_add,Fin.cons_zero,Fin.tail_cons,mul_assoc,mul_add,
        Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,weight_mass,(ih c).1,
        add_zero,one_mul,mul_zero]
    have g (c : Bool) :
        (∑ u : Tail n, weight p p (n+1) b (Fin.cons c u) *
          residual p (n+1) b (Fin.cons c u)^2) =
          transition p p b c * (noise p b c ^ 2 + n*v) := by
      have e (a t w z : ℝ) : a*w*(t+z)^2 = a*(w*t^2+2*t*(w*z)+w*z^2) := by ring
      simp only [weight,residual_add,Fin.cons_zero,Fin.tail_cons,e,← Finset.mul_sum,
        Finset.sum_add_distrib,← Finset.sum_mul,weight_mass,(ih c).1,(ih c).2,one_mul,
        mul_zero,add_zero,v]
    constructor
    · rw [splitRow,f,f];exact (one_step_moments p b).1
    · have e : transition p p b true + transition p p b false = 1 := by
        cases b <;> simp [transition]
      rw [splitRow,g,g,mul_add,mul_add (transition p p b false),add_add_add_comm,
        (one_step_moments p b).2,← add_mul,e,one_mul]
      unfold v;push_cast;ring

theorem error_variance (p : ℝ) (n : ℕ) :
    (∑ a : Word n, fullWeight p p n a * residual p n a.1 a.2 ^ 2) = n * (err p * (1-err p)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [fullWeight,mul_assoc,← Finset.mul_sum,(error_moments p n _).2]
  ring

end Ninth.Typical
