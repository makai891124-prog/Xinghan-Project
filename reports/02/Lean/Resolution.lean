import JointCost

/-! Nested budgets. First separation has the reverse of a distance's
order. A decreasing scale on it gives the strong triangle inequality. -/
namespace Resolution
open JointCost
variable {X : Type}
def Same (qs : List (Test X)) (k : Nat) (xs ys : List X) : Prop :=
  ∀ t : List (Test X), t.Sublist qs → t.length ≤ k → (rows t xs).Perm (rows t ys)

def First (qs : List (Test X)) (n : Nat) (xs ys : List X) : Prop :=
  ¬ Same qs n xs ys ∧ ∀ k, k < n → Same qs k xs ys

theorem nested {qs : List (Test X)} {k m : Nat} {xs ys : List X}
    (le : k ≤ m) (h : Same qs m xs ys) : Same qs k xs ys :=
  fun t sub tl => h t sub (Nat.le_trans tl le)

theorem chain {qs : List (Test X)} {k : Nat} {xs ys zs : List X}
    (h : Same qs k xs ys) (g : Same qs k ys zs) : Same qs k xs zs :=
  fun t sub tl => (h t sub tl).trans (g t sub tl)

theorem first_min {qs : List (Test X)} {a b c : Nat} {xs ys zs : List X}
    (h : First qs a xs ys) (g : First qs b ys zs) (r : First qs c xs zs) :
    min a b ≤ c := by
  apply Nat.le_of_not_gt
  intro lt
  exact r.1 (chain (h.2 _ (by omega)) (g.2 _ (by omega)))

theorem parity_first (n : Nat) : First (Parity.coords (n+1)) (n+1)
    (Parity.side (n+1) false) (Parity.side (n+1) true) := by
  obtain ⟨_,_,h,g⟩ := Parity.sharp_observed n
  exact ⟨fun e => h (e _ (.refl _) (by simp [Parity.length_coords])),
    fun k lt t sub le => g t sub (by omega)⟩

/-- Low digits first. The choice of this filtration is extra input. -/
abbrev Cong (p k x y : Nat) := x % p^k = y % p^k

theorem trunc {p k m x y : Nat} (le : k ≤ m) (h : Cong p m x y) : Cong p k x y := by
  have dv := Nat.pow_dvd_pow p le
  unfold Cong at *
  rw [← Nat.mod_mod_of_dvd x dv,h,Nat.mod_mod_of_dvd y dv]

theorem next_digit {p k x y : Nat} (h : Cong p k x y) (g : ¬ Cong p (k+1) x y) :
    ∀ m, ¬ Cong p m x y ↔ k+1 ≤ m := by
  intro m
  exact ⟨fun f => Nat.le_of_not_gt fun lt => f (trunc (by omega) h),
    fun le e => g (trunc le e)⟩

theorem one_nine : ∀ m, ¬ Cong 2 m 1 9 ↔ 4 ≤ m :=
  next_digit (k:=3) (by decide) (by decide)
end Resolution

