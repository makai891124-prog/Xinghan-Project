import TypicalIndependent
import Quantile

/-! Interpretation of the control trees on actual raw histories. A branch of the
tree can depend on every previous hit or miss and the initial raw sign. -/
open Seventh.Path Ninth.Control
noncomputable section
namespace Ninth.Typical

def score : {n : ℕ} → Tree n → Tail n → ℕ → ℕ
  | _, .stop, _, k => k
  | _, .ask modal good bad, u, k =>
      if modal = u 0 then score bad (Fin.tail u) (k+1)
      else score good (Fin.tail u) k

def costly (p : ℝ) {n : ℕ} (t : Bool → Tree n) (a : Word n) :=
  score (t a.1) (flags p n a.1 a.2) 0

theorem follow_score (n : ℕ) (u : Tail n) (k : ℕ) :
    score (follow n) u k = k + ones n u := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [follow,score,ones]
    cases h : u 0 <;> simp [ih]; omega

theorem follow_cost (p : ℝ) {n : ℕ} (a : Word (n+1)) :
    costly p (fun _ => follow (n+1)) a = count (errors p a) := by
  rw [costly,follow_score,zero_add,flags_count]

private theorem splitTree (n : ℕ) (f : Tail (n+1) → ℝ) :
    ∑ u, f u =
      (∑ u : Tail n, f (Fin.cons true u)) + (∑ u : Tail n, f (Fin.cons false u)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

theorem independent_score (r : ℝ) (f : ℕ → ℝ) {n : ℕ} (t : Tree n) (k : ℕ) :
    ∑ u, iid r n u * f (score t u k) = loss r f t k := by
  induction t generalizing k with
  | stop => simp [iid,score,loss]
  | @ask n b good bad g d =>
    rw [splitTree]
    cases b <;>
      simp [iid,score,loss,mul_assoc,← Finset.mul_sum,g,d,add_comm]

theorem control_row (p : ℝ) (f : ℕ → ℝ) {n : ℕ} (t : Tree n) (b : Bool) (k : ℕ) :
    ∑ u, weight p p n b u * f (score t (flags p n b u) k) = loss (err p) f t k := by
  exact (errors_iid p n b (fun u => f (score t u k))).trans
    (independent_score (err p) f t k)

theorem policy_mean (p : ℝ) (f : ℕ → ℝ) {n : ℕ} (t : Bool → Tree n) :
    ∑ a : Word n, fullWeight p p n a * f (costly p t a) =
      (loss (err p) f (t true) 0 + loss (err p) f (t false) 0) / 2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [fullWeight,costly,mul_assoc,← Finset.mul_sum,control_row]
  ring

theorem raw_optimal {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1) {f : ℕ → ℝ} (hf : Monotone f)
    {n : ℕ} (t : Bool → Control.Tree (n+1)) :
    (∑ a : Word (n+1), fullWeight p p (n+1) a * f (count (errors p a))) ≤
    (∑ a : Word (n+1), fullWeight p p (n+1) a * f (costly p t a)) := by
  have h : 2*err p ≤ 1 := by unfold err;linarith [min_le_left p (1-p),min_le_right p (1-p)]
  have q := fun t : Control.Tree (n+1) => optimal (err_bounds hp hP).1 h hf t
  simp only [← follow_cost,policy_mean]
  linarith [q (t true) 0,q (t false) 0]

theorem retained_cut {p δ : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1) (hd : 0 ≤ δ)
    {n : ℕ} (t : Bool → Control.Tree n) {s : Finset (Word n)} (hs : 1-δ ≤ mass p s)
    {h : ℕ} (cap : ∀ a ∈ s, costly p t a ≤ h) : Control.cut (err p) δ n ≤ h := by
  have e : 2*err p ≤ 1 := by unfold err;linarith [min_le_left p (1-p),min_le_right p (1-p)]
  have b := (err_bounds hp hP).1
  let f := fun a : Word n => fullWeight p p n a * Control.fail h (costly p t a)
  have upper : (∑ a, f a) ≤ δ := by
    have zero : ∑ a ∈ s, f a = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      simp [f,Control.fail,not_lt.mpr (cap a ha)]
    have lo : ∑ a ∈ sᶜ, f a ≤ mass p sᶜ := by
      refine Finset.sum_le_sum ?_
      intro a _
      exact mul_le_of_le_one_right (mul_nonneg (by norm_num)
        (weight_nn p p hp hP hp hP _ _ _)) (by unfold Control.fail; split <;> norm_num)
    have x := Finset.sum_add_sum_compl s f
    have y : mass p s + mass p sᶜ = 1 :=
      (Finset.sum_add_sum_compl s (fullWeight p p n)).trans (total_mass p n)
    linarith
  unfold f at upper
  rw [policy_mean] at upper
  have lower : avg (err p) n (Control.fail h) ≤ δ := by
    linarith [cheapest b e (t true) h,cheapest b e (t false) h]
  by_contra! hn
  exact ((cut_spec b (by linarith) hd n).2 _ hn).not_ge lower

theorem high_witness {p δ : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1) (hd : 0 ≤ δ) (hD : δ < 1)
    {n : ℕ} (t : Bool → Control.Tree n) {s : Finset (Word n)} (hs : 1-δ ≤ mass p s) :
    ∃ a ∈ s, Control.cut (err p) δ n ≤ costly p t a := by
  obtain ⟨a,ha,w⟩ := s.exists_max_image (costly p t) (retained_ne hD hs)
  exact ⟨a,ha,retained_cut hp hP hd t hs w⟩

end Ninth.Typical
