import Policy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Field.Basic

noncomputable section
open Filter Topology
namespace Ninth.Control
variable {r δ : ℝ}

def avg (r : ℝ) (n : ℕ) (f : ℕ → ℝ) := loss r f (follow n) 0

theorem average_mono (hr : 0 ≤ r) (hu : r ≤ 1) (n : ℕ) (f g : ℕ → ℝ)
    (h : ∀ k, k ≤ n → f k ≤ g k) : avg r n f ≤ avg r n g := by
  suffices ∀ t i : ℕ, t+i ≤ n → loss r f (follow t) i ≤ loss r g (follow t) i from
    this n 0 (by omega)
  intro t
  induction t with
  | zero => intro i hi; exact h i (by omega)
  | succ t ih =>
    intro i hi
    simp only [follow,loss,ite_true]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih i (by omega)) (by linarith))
      (mul_le_mul_of_nonneg_left (ih (i+1) (by omega)) hr)

theorem affine (r a b : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    avg r n (fun k => a*f k + b) = a*avg r n f + b := by
  suffices ∀ i, loss r (fun k => a*f k+b) (follow n) i =
      a * loss r f (follow n) i + b from this 0
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro i
    simp only [follow,loss,ite_true,ih]
    ring

theorem variance (r : ℝ) (n : ℕ) :
    avg r n (fun k => ((k:ℝ) - n*r)^2) = n*r*(1-r) := by
  have e (i t : ℕ) : loss r (fun k => ((k:ℝ)-n*r)^2) (follow t) i =
      ((i:ℝ)+t*r-n*r)^2+t*r*(1-r) := by
    induction t generalizing i with
    | zero => simp [loss,follow]
    | succ t ih =>
      simp only [follow,loss,ite_true,ih,Nat.cast_add,Nat.cast_one]
      ring
  unfold avg
  rw [e]
  simp

def fail (h k : ℕ) : ℝ := if h < k then 1 else 0

theorem cheapest (hr : 0 ≤ r) (hp : 2*r ≤ 1) {n : ℕ} (t : Tree n) (h : ℕ) :
    avg r n (fail h) ≤ loss r (fail h) t 0 := by
  apply optimal hr hp
  intro a b hab
  simp only [fail]
  split_ifs <;> first | omega | norm_num

theorem possible (r : ℝ) (hd : 0 ≤ δ) (n : ℕ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    ∃ k : ℕ, avg r n (fail k) ≤ δ := by
  refine ⟨n,?_⟩
  have h := average_mono hr hu n (fail n) (fun k => 0*fail n k + 0)
    (by intro k hk; simp [fail,not_lt.mpr hk])
  rw [affine,zero_mul,zero_add] at h
  exact h.trans hd

open scoped Classical in
def cut (r δ : ℝ) (n : ℕ) := sInf {k : ℕ | avg r n (fail k) ≤ δ}

theorem cut_spec (hr : 0 ≤ r) (hu : r ≤ 1) (hd : 0 ≤ δ) (n : ℕ) :
    avg r n (fail (cut r δ n)) ≤ δ ∧
    ∀ k, k < cut r δ n → δ < avg r n (fail k) := by
  refine ⟨Nat.sInf_mem (s := {k : ℕ | avg r n (fail k) ≤ δ}) (possible r hd n hr hu),?_⟩
  intro k hk
  exact lt_of_not_ge (fun h => not_le.mpr hk (Nat.sInf_le (s := {k : ℕ | avg r n (fail k) ≤ δ}) h))

theorem cut_bound (hr : 0 ≤ r) (hu : r ≤ 1) (hd : 0 < δ) (hD : δ < 1) (n : ℕ) :
    min δ (1-δ) * ((cut r δ n:ℝ)-n*r)^2 ≤ n*r*(1-r) := by
  set h := cut r δ n
  let s := ((h:ℝ)-n*r)^2
  have hs : 0 ≤ s := sq_nonneg _
  obtain ⟨lo,hi⟩ := cut_spec hr hu hd.le n
  change avg r n (fail h) ≤ δ at lo
  by_cases e : (h:ℝ) ≤ n*r
  · have t := average_mono hr hu n (fun k => -s*fail h k + s) (fun k => ((k:ℝ)-n*r)^2) (by
      intro k _
      unfold fail
      split
      · simp [sq_nonneg]
      · rename_i g
        have gm : (k:ℝ) ≤ h := by exact_mod_cast le_of_not_gt g
        simp only [mul_zero,zero_add]
        unfold s
        nlinarith)
    rw [affine,variance] at t
    apply le_trans _ t
    change min δ (1-δ)*s ≤ _
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right δ (1-δ)) hs]
  have hp : h ≠ 0 := by intro he;apply e;rw [he];simp;positivity
  have t := average_mono hr hu n (fun k => s*fail (h-1) k + 0) (fun k => ((k:ℝ)-n*r)^2) (by
    intro k _
    unfold fail
    split
    · rename_i g
      have gm : (h:ℝ) ≤ k := by exact_mod_cast (show h ≤ k by omega)
      simp only [mul_one,add_zero]
      unfold s
      nlinarith
    simp [sq_nonneg])
  rw [affine,variance,add_zero] at t
  apply le_trans _ t
  rw [mul_comm s]
  exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hi (h-1) (by change h-1 < h;omega)).le) hs

theorem cut_limit (hr : 0 ≤ r) (hu : r ≤ 1) (hd : 0 < δ) (hD : δ < 1) :
    Tendsto (fun n : ℕ => (cut r δ n : ℝ) / n) atTop (𝓝 r) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let c := min δ (1-δ)
  have hc : 0 < c := lt_min hd (by linarith)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (r*(1-r)/(c*ε^2))),eventually_gt_atTop (0:ℕ)] with n hn hn'
  have nn : (0:ℝ) < n := by exact_mod_cast hn'
  have h1 := (div_lt_iff₀ (by positivity : 0 < c*ε^2)).mp hn
  have h2 := mul_lt_mul_of_pos_left h1 nn
  have h3 : ((cut r δ n:ℝ)-n*r)^2 < (ε*n)^2 := by
    apply lt_of_mul_lt_mul_left _ hc.le
    have h4 := cut_bound hr hu hd hD n
    change c*_ ≤ _ at h4
    exact lt_of_le_of_lt h4 (by linarith)
  rw [Real.dist_eq,div_sub' nn.ne',abs_div,abs_of_pos nn, div_lt_iff₀ nn]
  exact (sq_lt_sq.mp h3).trans_eq (abs_of_pos (by positivity))

end Ninth.Control
