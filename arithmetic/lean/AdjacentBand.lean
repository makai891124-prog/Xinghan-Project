import Mathlib

namespace Xinghan.Adjacent
variable {l A : ℕ} {b : ℝ} {h : ℕ → ℝ}

/-- Telescoping with a real error budget on a natural interval. -/
theorem walk {u v : ℕ} (f : ℕ → ℝ) (_hb : 0 ≤ b)
    (hs : ∀ i, u ≤ i → i < v → |f (i+1) - f i| ≤ b)
    (hu : u ≤ v) : |f v - f u| ≤ ((v:ℝ) - u) * b := by
  induction v, hu using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have ih' := ih (fun i h₁ h₂ => hs i h₁ (by omega))
    have ht := abs_sub_le (f (n+1)) (f n) (f u)
    rw [Nat.cast_succ]
    linarith [hs n hn (by omega)]

theorem span {u v : ℕ} (f : ℕ → ℝ) (hb : 0 ≤ b)
    (hu : u ≤ l) (hv : v ≤ l)
    (hs : ∀ i, min u v ≤ i → i < max u v → |f (i+1) - f i| ≤ b) :
    |f u - f v| ≤ (l:ℝ)*b := by
  have go (i j : ℕ) (hij : i ≤ j) (hj : j ≤ l)
      (hw : ∀ t, i ≤ t → t < j → |f (t+1) - f t| ≤ b) :
      |f j - f i| ≤ (l:ℝ)*b := by
    refine (walk f hb hw hij).trans (mul_le_mul_of_nonneg_right ?_ hb)
    have h' : (j:ℝ) ≤ l := by exact_mod_cast hj
    linarith [Nat.cast_nonneg (α := ℝ) i]
  rcases le_total u v with huv|hvu
  · rw [abs_sub_comm]
    exact go u v huv hv (fun i x y => hs i (by omega) (by omega))
  · exact go v u hvu hu (fun i x y => hs i (by omega) (by omega))

def Row (l A : ℕ) (h : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ j k : ℕ, 1 ≤ j → j ≤ l → 1 ≤ k → k ≤ l → (j+k=A ∨ j+k=A+1) →
     |h j + h k| ≤ b

/-- Two consecutive anti-diagonals pin the entire involved interval. -/
theorem adjacent (hb : 0 ≤ b) (_ha : 2 ≤ A) (hal : A+1 ≤ 2*l)
    (hr : Row l A h b) (j : ℕ) (hj : 1 ≤ j) (hjl : j ≤ l)
    (hl : A ≤ j+l) (hu : j ≤ A) :
    |h j| ≤ (2*(l:ℝ)+1)*b := by
  let m := (A+1)/2
  have hm : 1 ≤ m ∧ m ≤ l ∧ A ≤ m+l ∧ m ≤ A := by unfold m; omega
  have hmid := hr m m hm.1 hm.2.1 hm.1 hm.2.1 (by unfold m; omega)
  have h0 : |h m| ≤ b := by rw [abs_le] at hmid ⊢; constructor <;> linarith
  have hw : |h j - h m| ≤ (l:ℝ)*(2*b) := by
    refine span h (by positivity) hjl hm.2.1 ?_
    intro i hi hi'
    have ht := hr i (A-i) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hs := hr (i+1) (A-i) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [abs_le] at ht hs ⊢
    constructor <;> linarith
  have hx := abs_sub_le (h j) (h m) 0
  simp only [sub_zero] at hx
  linarith

theorem third {m : ℕ} {f : ℕ → ℝ} {e : ℝ} (hm : 2 ≤ m)
    (he : 0 ≤ e) (hs : |f (m+1)| ≤ e)
    (hr : Row (2*m) (3*m+1) (fun i => f i - 1/2) e) :
    1/2 ≤ (4*(m:ℝ)+2)*e := by
  have ht := adjacent (l:=2*m) (A:=3*m+1) he (by omega) (by omega) hr (m+1)
    (by omega) (by omega) (by omega) (by omega)
  norm_num at ht
  linarith [(abs_le.mp ht).1,(abs_le.mp hs).2]

end Xinghan.Adjacent
