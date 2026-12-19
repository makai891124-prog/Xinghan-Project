import Mathlib

namespace Xinghan.ThinStrip
variable {e : ℝ} {m : ℕ}

theorem chain (u v : ℕ → ℝ) (h : ∀ i, i < m →
    |u i + v i - 1| ≤ e ∧ |u (i+1) + v i - 1| ≤ e) :
    |u m - u 0| ≤ 2*m*e := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := abs_le.mp (ih (fun i hi => h i (by omega)))
    have a := abs_le.mp (h m (by omega)).1
    have b := abs_le.mp (h m (by omega)).2
    rw [Nat.cast_succ]
    exact abs_le.mpr (by constructor <;> linarith)

theorem pair_barrier (u v : ℕ → ℝ) (h0 : |u 0| ≤ e) (hm : |2*u m-1| ≤ e)
    (h : ∀ i, i < m → |u i + v i - 1| ≤ e ∧ |u (i+1) + v i - 1| ≤ e) :
    1 ≤ (4*m+3)*e := by
  linarith [(abs_le.mp (chain u v h)).2, (abs_le.mp h0).2, (abs_le.mp hm).1]

/-- Two neighboring antidiagonals determine the entry at one endpoint. -/
theorem turn (d : ℕ → ℝ) (h : ∀ j k, j+k = m ∨ j+k+1 = m →
    |d j + d k| ≤ 2*e) : |d 0| ≤ (2*m+1)*e := by
  have steps (j : ℕ) (hj : j ≤ m) : |d j - d 0| ≤ 4*j*e := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := abs_le.mp (ih (by omega))
      have a := abs_le.mp (h j (m-(j+1)) (by omega))
      have b := abs_le.mp (h (j+1) (m-(j+1)) (by omega))
      rw [Nat.cast_succ]
      exact abs_le.mpr (by constructor <;> linarith)
  have ha := abs_le.mp (steps m le_rfl)
  have hb := abs_le.mp (h 0 m (by omega))
  exact abs_le.mpr (by constructor <;> linarith)

def band (g w : ℕ → ℕ → ℝ) (e : ℝ) (m : ℕ) : Prop :=
  ∀ i j k, i ≤ m → j+k ≤ m → i ≤ j+k+1 → j+k ≤ i+1 →
    |1 + g i j + g i k + w j k| ≤ e

theorem cross (g w : ℕ → ℕ → ℝ) (h : band g w e (m+1)) :
    |g (m+1) 0 - g m 0| ≤ (2*((m:ℝ)+1)+1)*e := by
  have ha : |g (m+1) 0 - g m 0| ≤ (2*((m+1:ℕ):ℝ)+1)*e := by
    apply turn (m := m+1) (fun j => g (m+1) j - g m j)
    intro j k hj
    have hu := abs_le.mp (h m j k (by omega) (by omega) (by omega) (by omega))
    have hv := abs_le.mp (h (m+1) j k le_rfl (by omega) (by omega) (by omega))
    exact abs_le.mpr (by constructor <;> linarith)
  simpa using ha

theorem drift (g w : ℕ → ℕ → ℝ) (h : band g w e m) :
    |g m 0 - g 0 0| ≤ m*((m:ℝ)+2)*e := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh : band g w e m := fun i j k hi hk => h i j k (by omega) (by omega)
    have hu := abs_le.mp (ih hh)
    have hv := abs_le.mp (cross g w h)
    rw [Nat.cast_succ]
    exact abs_le.mpr (by constructor <;> linarith)

theorem triple_barrier (g w : ℕ → ℕ → ℝ) (h : band g w e m)
    (hg : g 0 0 = w 0 0) (hend : |g m 0| ≤ 2*e) :
    1 ≤ (3*m*((m:ℝ)+2)+7)*e := by
  have h0 := abs_le.mp (h 0 0 0 (by omega) (by omega) (by omega) (by omega))
  linarith [(abs_le.mp (drift g w h)).2,(abs_le.mp hend).1]

noncomputable def adjusted (a b ab : ℝ) : ℝ := ab - (a+b)/2

theorem triple_value (a b c ab ac bc : ℝ) :
    1 + adjusted a b ab + adjusted a c ac + adjusted b c bc =
    1 - a - b - c + ab + ac + bc := by unfold adjusted; ring

theorem endpoint (a b ab : ℝ) (ha : |a| ≤ e) (hb : |b| ≤ e) (hc : |ab| ≤ e) :
    |adjusted a b ab| ≤ 2*e := by
  unfold adjusted
  rw [abs_le] at *
  constructor <;> linarith
end Xinghan.ThinStrip
