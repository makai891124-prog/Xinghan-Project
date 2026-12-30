import TreeOmit

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {p q e f : List (ℕ × ℕ)} {D : ℕ}

variable {V W Z : Finset (List (ℕ × ℕ))}

/-- Each readable ordered pair appears once, regardless of the number
    of common label sequences. n counts leaves. -/
def accepted (n : ℕ) : Finset (List (ℕ × ℕ)) := (pool n n).filter viable

lemma accepted_iff : p ∈ accepted n ↔ p.length = n ∧ viable p := by
  rw [accepted,Finset.mem_filter,in_pool]
  constructor
  · exact fun g => ⟨g.1.2,g.2⟩
  rintro ⟨a,b⟩
  refine ⟨⟨?_,a⟩,b⟩
  obtain ⟨T,U,e,_,rfl⟩ := b
  rw [paired_len e] at a
  exact bounded_pair e (by omega)

lemma common_price (n : ℕ) : bank n (accepted n) =
    (4 * (accepted n).card) * (unitSize n)^n := by
  have k (p) (e : p ∈ accepted n) : coins n p = 4 * (unitSize n)^n := by
    obtain ⟨a,T,U,d,_,rfl⟩ := accepted_iff.mp e
    rw [paired_len d] at a
    rw [coin_pair d (by omega),a]
  rw [bank,Finset.sum_congr rfl k,Finset.sum_const,smul_eq_mul]
  ring

lemma less_block (a : deg A + 1 = m) (b : deg A = deg B) (g : m ≤ n) :
    bank n ((pool n m).erase (paired A B)) ≤ (16^m - 4) * (unitSize n)^m := by
  have p : paired A B ∈ pool n m :=
    in_pool.mpr ⟨bounded_pair b (by omega),(paired_len b).trans a⟩
  have r := missing_one p
  rw [coin_pair b (by omega),a,mul_pow] at r
  rw [Nat.sub_mul]
  omega

/-- One obstruction forces an exponential loss at every multiple.
    No asymptotics or unbounded sums are used. -/
theorem block_bound (a : deg A + 1 = m) (b : deg A = deg B) (j : ¬ shared A B)
    (r : 0 < k) : 4 * (accepted (m*k)).card ≤ (16^m - 4)^k := by
  let q := paired A B
  have w : accepted (m*k) ⊆ omissions (m*k) q (m*k) := by
    intro p e
    obtain ⟨h,s⟩ := Finset.mem_filter.mp e
    exact Finset.mem_filter.mpr ⟨h,excludes s b j⟩
  have y : bank (m*k) (accepted (m*k)) ≤ bank (m*k) (omissions (m*k) q (m*k)) :=
    Finset.sum_le_sum_of_subset w
  have g : m ≤ m*k := by simpa using Nat.mul_le_mul_left m (show 1 ≤ k from r)
  have t := (y.trans (omission_iter _ _ _ _)).trans (Nat.pow_le_pow_left (less_block a b g) k)
  rw [common_price,mul_pow,← pow_mul] at t
  exact Nat.le_of_mul_le_mul_right t (Nat.pow_pos (Nat.pow_pos (by decide)))

def DensityGoal : Prop :=
  ∀ m : ℕ, 0 < m → ∃ k : ℕ, 0 < k ∧ (16^m - 4)^k < 4 * (accepted (m*k)).card

theorem density_suffices (s : DensityGoal) : TreeGoal := by
  intro T U g
  obtain ⟨k,h,t⟩ := s (deg T+1) (by omega)
  by_contra j
  exact (Nat.not_lt_of_le (block_bound rfl g j h)) t

end Canopy

end Xinghan.Plane
