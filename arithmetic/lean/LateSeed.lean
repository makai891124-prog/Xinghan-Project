import RowProbe

namespace Xinghan.Late
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Finset Filter
open scoped Classical

variable {p q r m x y z a b t N B H : ℕ} {c θ C : ℝ}

/-- The exceptional non-low vertices are designated by a local test.
Base vertices are allowed unconditionally. -/
def SeedAt (c : ℝ) (x : ℕ) :=
  x ≤ 2 ∨ (¬shortage c x ∧ ∀ y, Fall x y → shortage c y)

def Rare (c : ℝ) (x : ℕ) := 2 < x ∧ shortage c x

def Closed (c : ℝ) (x : ℕ) := ∀ y, Drain x y → Rare c y

theorem Closed.self (a : Closed c x) : Rare c x := a _ (.stop _)

theorem Closed.child (h : Closed c x) (u : Fall x y) : Closed c y :=
  fun _ d => h _ (.cons u d)

theorem seed_route (n : ¬Rare c x) : ∃ z, Drain x z ∧ SeedAt c z := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases b : x ≤ 2
    · exact ⟨x,.stop x,.inl b⟩
    by_cases q : ∀ y, Fall x y → shortage c y
    · exact ⟨x,.stop x,.inr ⟨fun t => n ⟨by omega,t⟩,q⟩⟩
    push Not at q
    obtain ⟨y,e,a⟩ := q
    obtain ⟨z,t,s⟩ := ih y e.lt (fun h => a h.2)
    exact ⟨z,.cons e t,s⟩

theorem open_route (a : ¬Closed c x) : ∃ z, Drain x z ∧ SeedAt c z := by
  unfold Closed at a
  push Not at a
  obtain ⟨y,g,k⟩ := a
  obtain ⟨z,t,s⟩ := seed_route k
  refine ⟨z,?_,s⟩
  clear k
  induction g with
  | stop => exact t
  | cons e _ ih => exact .cons e (ih t)

theorem count_gap (h : LowInput c θ) (d : 0 ≤ θ) (g : θ < 1) (u : 0 < c) :
    ∀ᶠ x : ℕ in atTop,
      2*((((range (x+1)).filter (shortage c)).card:ℝ)) *
        Real.log (2*(x:ℝ))^2 < c*(2*(x:ℝ)) := by
  obtain ⟨K,k,hk⟩ := h
  have little := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr g)).bound
    (show 0 < c/(4*K) by positivity)
  have tend : Tendsto (fun x : ℕ => 2*(x:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [tend.eventually little,eventually_ge_atTop 1] with x l hx
  have xp : (0 : ℝ) < x := by exact_mod_cast hx
  change ‖Real.log (2*(x:ℝ)) ^ (2:ℝ)‖ ≤ c/(4*K)*‖(2*(x:ℝ))^(1-θ)‖ at l
  rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (by positivity)] at l
  have b := (hk x hx).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow xp.le
      (show (x:ℝ) ≤ 2*x by linarith) d) k.le)
  refine lt_of_le_of_lt
    (mul_le_mul (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2))
      l (sq_nonneg _) (by positivity)) ?_
  rw [show 2*(K*(2*(x:ℝ))^θ)*(c/(4*K)*(2*(x:ℝ))^(1-θ)) =
      c/2*((2*(x:ℝ))^θ*(2*(x:ℝ))^(1-θ)) by field_simp; ring,
    ←Real.rpow_add (by positivity : (0:ℝ) < 2*x),show θ+(1-θ)=1 by ring,
    Real.rpow_one]
  linarith [mul_pos u xp]

theorem finite_seeds (h : LowInput c θ) (d : 0 ≤ θ) (g : θ < 1) (u : 0 < c) :
    ∃ N : ℕ, ∀ x, SeedAt c x → x < N := by
  obtain ⟨M,k⟩ := eventually_atTop.mp (count_gap h d g u)
  refine ⟨M+3,fun x a => lt_of_not_ge fun l => ?_⟩
  rcases a with a|⟨a,e⟩
  · omega
  apply a
  have b : children x ⊆ (range (x+1)).filter (shortage c) := by
    intro y hy
    have f := cm.mp hy
    exact mem_filter.mpr ⟨mem_range.mpr (by have := f.lt;omega),e _ f⟩
  have j := (pc (show 2 < x by omega)).trans (Nat.mul_le_mul_left 2 (card_le_card b))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast j :
    (pairs (2*x):ℝ) ≤ 2*((((range (x+1)).filter (shortage c)).card:ℝ))) (sq_nonneg _))
    (k x (by omega))

end Xinghan.Late

