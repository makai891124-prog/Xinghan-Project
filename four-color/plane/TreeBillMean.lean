import TreeSplit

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

lemma unroll (D k : ℕ) (f r : Stamp → ℕ) :
    (∑ x ∈ pool D (3*(k+1)), f x * bill r (k+1) x) =
      ∑ p ∈ pool D 3, (∑ q ∈ pool D (3*k), f (p ++ q) * bill r k q) * r p := by
  rw [Nat.mul_succ,add_comm,divide_pool]
  refine Finset.sum_congr rfl (fun p h => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [bill_cons _ _ (in_pool.mp h).2]
  ring

theorem price_exact (d : 1 ≤ D) (f : Stamp → ℕ) (k : ℕ)
    (m : ∀ p q : Stamp, f (p ++ highBlock ++ q) * u₀ + f (p ++ lowBlock ++ q) * u₁ =
      (f (p ++ highBlock ++ q) + f (p ++ lowBlock ++ q)) * u₂) :
    (∑ x ∈ pool D (3*k), f x * bill (tariff u₀ u₁ u₂) k x) =
      (∑ x ∈ pool D (3*k), f x) * u₂^k := by
  induction k generalizing f with
  | zero => simp [bill]
  | succ k ih =>
    rw [unroll,Nat.mul_succ,add_comm,divide_pool]
    have j (p : Stamp) :
        (∑ q ∈ pool D (3*k), f (p ++ q) * bill (tariff u₀ u₁ u₂) k q) =
        (∑ q ∈ pool D (3*k), f (p ++ q)) * u₂^k := by
      apply ih (fun q => f (p ++ q))
      intro x y
      simpa only [List.append_assoc] using m (p ++ x) y
    let F := fun p => ∑ q ∈ pool D (3*k), f (p ++ q)
    have b : F highBlock * u₀ + F lowBlock * u₁ = (F highBlock + F lowBlock) * u₂ := by
      unfold F
      rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun q _ => m [] q)
    calc
      _ = (∑ p ∈ pool D 3, F p * tariff u₀ u₁ u₂ p) * u₂^k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [j,mul_right_comm]
      _ = _ := by rw [price_one d F b,mul_assoc,←pow_succ']

end Canopy

end Xinghan.Plane
