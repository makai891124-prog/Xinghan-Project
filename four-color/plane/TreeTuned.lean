import TreeBillCost

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

variable {p q e f : List (ℕ × ℕ)} {D : ℕ}

variable {u₀ u₁ u₂ : ℕ}

/-- Three versus six on the distinguished blocks, four elsewhere.
    Divide the resulting count by 4^k for the original units. -/
def tuned (k : ℕ) (p : Stamp) := amount p * bill (tariff 3 6 4) k p

def probe (k : ℕ) (p : Stamp) := bill (tariff 6 3 5) k p

lemma bill_pos (p : Stamp) (k : ℕ) : 0 < bill (tariff 3 6 4) k p := by
  induction k generalizing p with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [bill]
    apply Nat.mul_pos _ (ih _)
    unfold tariff
    split_ifs <;> decide

theorem tuned_iff (k : ℕ) (p : Stamp) : 0 < tuned k p ↔ viable p := by
  rw [←amount_iff,tuned]
  exact ⟨fun i => Nat.pos_of_ne_zero (fun e => by rw [e,zero_mul] at i; omega),
    fun i => Nat.mul_pos i (bill_pos _ _)⟩

theorem tuned_sum (d : 1 ≤ D) (k : ℕ) :
    (∑ p ∈ pool D (3*k), tuned k p) =
    (∑ p ∈ pool D (3*k), amount p) * 4^k := by
  apply price_exact d amount k
  intro p q
  rw [twice_local p q]
  ring

theorem probe_sum (d : 1 ≤ D) (k : ℕ) :
    (∑ p ∈ pool D (3*k), amount p * probe k p) =
    (∑ p ∈ pool D (3*k), amount p) * 5^k := by
  apply price_exact d amount k
  intro p q
  rw [twice_local p q]
  ring

theorem tuned_cost (d : 1 ≤ D) (k : ℕ) :
    (∑ p ∈ pool D (3*k), (tuned k p)^2) ≤
    (∑ p ∈ pool D (3*k), (amount p)^2) * (4^2)^k := by
  simp only [tuned,mul_pow,bill_square]
  apply price_cap d (fun z => (amount z)^2) k
  intro p q
  rw [twice_local p q,mul_pow]
  ring_nf
  omega

end Canopy

end Xinghan.Plane
