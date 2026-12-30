import TreeGrowth

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {u v : List Bool} {d f : Bool} {G H : Finset Shape}

lemma first_order (a n : ℕ) : (n+1) * a^n ≤ (a+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ((n+1)*a^n)*a + a^(n+1) := by ring
      _ ≤ (a+1)^(n+1)*a + (a+1)^(n+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right a ih) (Nat.pow_le_pow_left (Nat.le_succ a) _)
      _ = _ := by rw [pow_succ (a+1) (n+1),mul_add,mul_one]

def trial (m a : ℕ) := (4 * (5*m)^4 * a^5 + 1)*5

/-- Five applications of a first order bound beat a fourth power.
    This gives a concrete finite size instead of a limit. -/
lemma beats_power (m a : ℕ) (p : 0 < a) :
    4 * (m * trial m a)^4 * a^(trial m a) < (a+1)^(trial m a) := by
  let t := 4 * (5*m)^4 * a^5
  let v := t+1
  have h : 0 < v^4 * (a^t)^5 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.pow_pos p))
  have e : t < v := Nat.lt_succ_self _
  change 4 * (m*(v*5))^4 * a^(v*5) < (a+1)^(v*5)
  calc
    _ = t * (v^4 * (a^t)^5) := by
      have f : a^(v*5) = (a^t)^5 * a^5 := by rw [pow_mul]; unfold v; rw [pow_succ a t,mul_pow]
      rw [f]
      unfold t
      ring
    _ < v * (v^4 * (a^t)^5) := Nat.mul_lt_mul_of_pos_right e h
    _ = (v * a^t)^5 := by ring
    _ ≤ ((a+1)^v)^5 := Nat.pow_le_pow_left (first_order a t) _
    _ = _ := (pow_mul _ _ _).symm

lemma compare_bound (h : 0 < m) :
    ∃ k : ℕ, 0 < k ∧ 4 * (m*k)^4 * (16^m - 4)^k < 16^(m*k) := by
  have s : 16 ≤ (16:ℕ)^m := by simpa using Nat.pow_le_pow_right (n:=16) (by decide) h
  let a := 16^m-4
  have d : 0 < a := by unfold a; omega
  have t : a+1 ≤ 16^m := by unfold a; omega
  refine ⟨trial m a,by unfold trial; omega,?_⟩
  rw [pow_mul 16]
  exact lt_of_lt_of_le (beats_power m a d) (Nat.pow_le_pow_left t _)

theorem density_necessary (k : TreeGoal) : DensityGoal := by
  intro m h
  obtain ⟨x,g,e⟩ := compare_bound h
  refine ⟨x,g,?_⟩
  by_contra j
  have a := full_growth k (Nat.mul_pos h g)
  apply (Nat.not_lt_of_le (a.trans ?_)) e
  calc
    _ = 4 * (m*x)^4 * (4 * (accepted (m*x)).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_not_gt j)

theorem density_iff : DensityGoal ↔ TreeGoal := ⟨density_suffices,density_necessary⟩

end Canopy

end Xinghan.Plane
