import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! At each node choose either the modal prediction or its opposite.
Both subtrees can depend on the entire transcript. -/
noncomputable section
namespace Ninth.Control
inductive Tree : ℕ → Type where
  | stop : Tree 0
  | ask {n} : Bool → Tree n → Tree n → Tree (n+1)

def follow : (n : ℕ) → Tree n
  | 0 => .stop
  | n+1 => .ask true (follow n) (follow n)

def loss (r : ℝ) (f : ℕ → ℝ) : {n : ℕ} → Tree n → ℕ → ℝ
  | _, .stop, k => f k
  | _, .ask b good bad, k =>
    let u := if b then r else 1-r
    (1-u) * loss r f good k + u * loss r f bad (k+1)

variable {r : ℝ} {f : ℕ → ℝ} (hr : 0 ≤ r) (hr' : 2*r ≤ 1) (hf : Monotone f)
include hr hr' hf

theorem follow_mono (n : ℕ) : Monotone (loss r f (follow n)) := by
  induction n with
  | zero => simpa [Monotone,follow,loss] using hf
  | succ n ih =>
    intro i j hij
    simp only [follow,loss,ite_true]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hij) (by linarith))
      (mul_le_mul_of_nonneg_left (ih (Nat.add_le_add_right hij _)) hr)

/-- Optimal for every increasing terminal loss, including every upper-tail test. -/
theorem optimal {n : ℕ} (t : Tree n) (k : ℕ) :
    loss r f (follow n) k ≤ loss r f t k := by
  induction t generalizing k with
  | stop => exact le_rfl
  | @ask n b l h il ih =>
    simp only [follow,loss,ite_true]
    let u := if b then r else 1-r
    have hu : r ≤ u := by cases b <;> simp [u]; linarith
    have hU : u ≤ 1 := by cases b <;> simp [u] <;> linarith
    have hd := follow_mono hr hr' hf n (Nat.le_succ k)
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (il k) (sub_nonneg.mpr hU))
      (mul_le_mul_of_nonneg_left (ih (k+1)) (hr.trans hu)))
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hd)]

omit hr hr' hf in
theorem exponential (A B : ℝ) (n k : ℕ) :
    loss r (fun j => A^j) (follow n) k * B^n =
    A^k * ((1-r)*B+r*(B*A))^n := by
  induction n generalizing k with
  | zero => simp [loss,follow]
  | succ n ih =>
    simp only [follow,loss,ite_true]
    rw [pow_succ B,← mul_assoc,add_mul,mul_assoc,mul_assoc r,ih,ih,pow_succ A,
      pow_succ ((1-r)*B+r*(B*A))]
    ring

omit hr hr' hf in
theorem mean_rate (A B : ℝ) (hb : 0 < B) (n : ℕ) :
    loss r (fun j => (A/B)^j) (follow n) 0 * B^n =
    ((1-r)*B+r*A)^n := by
  rw [exponential,pow_zero,one_mul,mul_div_cancel₀ _ hb.ne']

omit hr hr' hf in
theorem threshold (C m : ℝ) (hm : 0 < m) (n : ℕ) (M : ℝ) :
    M * ((1-r)*(C-m) + r*(C+m))^n = M * (C - m*(1-2*r))^n ∧
    (((1-r)*(C-m) + r*(C+m)) < C ↔ 2*r < 1) := by
  rw [show (1-r)*(C-m)+r*(C+m) = C - m*(1-2*r) by ring]
  constructor
  · rfl
  rw [sub_lt_self_iff, mul_pos_iff_of_pos_left hm, sub_pos]

end Ninth.Control
