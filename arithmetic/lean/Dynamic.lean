import Mathlib
namespace Xinghan.Dynamic
variable {a u q t d : ℝ}

theorem debit (h : 0.5537 ≤ t) :
    0.011*(t-0.022)/(t-0.044) < 0.01155 := by
  rw [div_lt_iff₀ (by linarith : 0 < t-0.044)]
  linarith

theorem initial (h : 0.103 ≤ a) (k : a ≤ 0.135)
    (l : 0.3112 ≤ u) (r : u ≤ 0.3113) :
    |u-(0.25+(1/6-a)/4)| ≤ 0.056 := by
  rw [abs_le]
  constructor <;> linarith

theorem shrink (h : 0.008 < |u|) (l : 0.001 ≤ d) (r : d ≤ 0.014) :
    abs (|u| - d) ≤ |u| - 0.001 := by
  rw [abs_le]
  constructor <;> linarith

theorem endpoints (a u q B C : ℝ) (hl : 0.103 ≤ a) (_hr : a ≤ 0.135)
    (hb : B = 1/6-a) (hc : C = 0.25 + B/4) (uh : u ≤ 0.3113) (qh : q ≤ 0.3113)
    (hs : |u+q-2*C| ≤ B/2-0.0001) (hs' : u ≤ C+0.01410 ∨ 2*C ≤ u+q) :
    0.5+0.0001 ≤ u+q ∧ a+u+q ≤ 2/3-0.0001 ∧ (1-a-u)/3 < q ∧
    q < (1-a-u)/2 ∧ 0.18 < q := by
  rw [abs_le] at hs
  rcases hs' with h|h <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem lengths (h : a ≤ 0.135) (B H : ℝ)
    (b : B = 1/6-a) (v : H = B/2-0.0001) :
    0.01155 < (0.014-0.001:ℝ) ∧ 0.014 < H ∧ 0.008+0.00585 < H ∧
    0.01155 < (2*0.00585:ℝ) ∧
    0.01155 < min (2*0.00825) (min (2*H) (0.00825+H-2*0.00585)) ∧
    2*0.01155 < 2*H-0.00825 := by
  simp only [lt_min_iff]
  refine ⟨?_,?_,?_,?_,⟨?_,?_,?_⟩,?_⟩ <;> linarith

theorem meeting_length (u v k h : ℝ)
    (w : 0.01155 < 2*k) (b : 0.01155 < 2*h) (d : 0.01155 < k+h-|u-v|) :
    0.01155 < min (u+k) (v+h) - max (u-k) (v-h) := by
  have dl := le_abs_self (u-v)
  have dr := neg_le_abs (u-v)
  rw [lt_sub_iff_add_lt, lt_min_iff]
  constructor <;> rw [← lt_sub_iff_add_lt', max_lt_iff] <;> constructor <;> linarith

theorem triangle (v w z : ℝ) (h : |v+w| ≤ 0.0005)
    (g : |v+z| ≤ 0.0005) (k : |w+z| ≤ 0.0005) : |v| ≤ 0.00075 := by
  rw [abs_le] at *
  constructor <;> linarith

theorem next_bound (v w : ℝ) (h : |v+w| ≤ 0.0005) : |v| ≤ |w| + 0.0005 := by
  have hi := abs_sub (v+w) w
  rw [add_sub_cancel_right] at hi
  linarith

variable {α : Type*}

structure Supply (r f : α → ℝ) (G : ℕ → α → Prop) (Adj : α → α → Prop) : Prop where
  step : ∀ n u, G (n+1) u → 0.05 < |f u| → 0.008 < r u →
    ∃ v, G n v ∧ r v ≤ r u - 0.001 ∧ |f u + f v| ≤ 0.0005
  near : ∀ n u, G (n+1) u → 0.05 < |f u| → r u ≤ 0.008 →
    ∃ v, G n v ∧ r v ≤ 0.00585 ∧ |f u + f v| ≤ 0.0005
  turn : ∀ n v, G (n+1) v → 0.05 < |f v| → r v ≤ 0.00585 →
    ∃ w, G n w ∧ r w ≤ 0.01410 ∧ |f v + f w| ≤ 0.0005 ∧ Adj v w
  meet : ∀ n v w, G (n+2) v → G (n+1) w → 0.05 < |f v| → 0.05 < |f w| →
    r v ≤ 0.00585 → r w ≤ 0.01410 → Adj v w →
    ∃ z, |f v + f z| ≤ 0.0005 ∧ |f w + f z| ≤ 0.0005

variable {r f : α → ℝ} {G : ℕ → α → Prop} {Adj : α → α → Prop}

theorem near_bound (s : Supply r f G Adj) (n : ℕ) (u : α)
    (hu : G (n+3) u) (ru : r u ≤ 0.008) : |f u| ≤ 0.051 := by
  by_contra! h
  obtain ⟨v,hv,rv,av⟩ := s.near _ _ hu (by linarith) ru
  have ev := next_bound _ _ av
  obtain ⟨w,hw,rw,aw,ad⟩ := s.turn _ _ hv (by linarith) (by linarith)
  have ew := next_bound _ _ aw
  obtain ⟨z,az,bz⟩ := s.meet n v w hv hw (by linarith) (by linarith) rv rw ad
  linarith [triangle _ _ _ aw az bz]

theorem move_bound (s : Supply r f G Adj) (n : ℕ) (u : α)
    (hu : G (n+3) u) (ru : r u ≤ 0.008 + n*0.001) :
    |f u| ≤ 0.051 + n*0.0005 := by
  induction n generalizing u with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at ru ⊢
    exact near_bound s 0 u hu ru
  | succ n ih =>
    rw [Nat.cast_succ] at ru ⊢
    have hn : (0:ℝ) ≤ n := by positivity
    by_cases hh : r u ≤ 0.008
    · linarith [near_bound s (n+1) u hu hh]
    by_cases he : |f u| ≤ 0.05
    · linarith
    obtain ⟨v,hv,rv,av⟩ := s.step (n+3) _ hu (by linarith) (by linarith)
    linarith [next_bound _ _ av,ih v hv (by linarith)]

theorem at_sixty (s : Supply r f G Adj) (u : α)
    (hu : G 60 u) (ru : r u ≤ 0.056) : |f u| ≤ 0.0795 := by
  have h := move_bound s 57 u hu (by norm_num; linarith)
  norm_num at h
  linarith
end Xinghan.Dynamic

