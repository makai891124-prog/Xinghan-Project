import FifteenDiamondLaw

/-!
每段的带号和要非零，五条内部边就得至少分到一个点。
再把全局总数向上补到三的倍数，得到一般下界。
-/
namespace Xinghan.Marked.Diamond

open Q Side

variable {i j k n r : Nat} {b c d : Edge → P} {t x y : P}

def target (k : Nat) := 3*((k+2)/3)

def pad (k : Nat) := target k - k

theorem rounding (k : Nat) : k + pad k = target k ∧ pad k ≤ 2 ∧ target k % 3 = 0 := by
  unfold pad target
  omega

theorem lower_block (v : turnSum i d ≠ .z) : 1 ≤ mass (inside i) d := by
  by_cases h : 1 ≤ mass (inside i) d
  · exact h
  have zero : ∀ x∈inside i, d x=.z := by
    intro x m
    have all : ∀ l : List Edge, mass l d < 1 → ∀ e∈l, d e=.z := by
      intro l
      induction l with
      | nil => simp
      | cons e l ih =>
        intro k u t
        rw [mass] at k
        rcases List.mem_cons.mp t with rfl|t
        · cases g : d u <;> simp [g,dots] at k ⊢
        exact ih (by omega) _ t
    exact all _ (Nat.lt_of_not_ge h) _ m
  rw [turn_eq,zero _ (by simp [inside]),zero _ (by simp [inside]),
    zero _ (by simp [inside]),zero _ (by simp [inside])] at v
  exact (v rfl).elim

theorem lower_bulk (t : Clean n d) : n ≤ mass (bulk n) d := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have a := lower_block (t n (Nat.lt_succ_self _))
    have b := ih (fun i m => t i (Nat.lt_succ_of_lt m))
    rw [bulk,Branch.cost_right]; omega

theorem lower (h : score (ring n) d ≠ 0) :
    target (n+1) ≤ mass (names (ring n)) d := by
  obtain ⟨t,m⟩ := (detects n d).mp h
  have f : n+1 ≤ mass (names (ring n)) d := by
    rw [mass_perm (all_names n),roster,Branch.cost_right]
    exact Nat.le_trans (lower_bulk t) (Nat.le_add_right _ _)
  unfold target
  omega

end Xinghan.Marked.Diamond
