import TreeFees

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

variable {Z : Shape} {X Y : Stamp}

variable {u₀ u₁ u₂ : ℕ}

lemma unroll_tile (D k : ℕ) (f r : Stamp → ℕ) :
    (∑ x ∈ pool D (periodSize T*(k+1)), f x * bundle (periodSize T) r (k+1) x) =
      ∑ p ∈ pool D (periodSize T), (∑ q ∈ pool D (periodSize T*k), f (p ++ q) * bundle (periodSize T) r k q) * r p := by
  rw [Nat.mul_succ,add_comm,divide_pool]
  refine Finset.sum_congr rfl (fun p h => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [bundle_cons _ _ (in_pool.mp h).2]
  ring

theorem exact_tile_fee (d : periodSize T ≤ D) (f : Stamp → ℕ) (k : ℕ)
    (m : ∀ p q : Stamp, f (p ++ (leftRow T) ++ q) * u₀ + f (p ++ (rightRow T) ++ q) * u₁ =
      (f (p ++ (leftRow T) ++ q) + f (p ++ (rightRow T) ++ q)) * u₂) :
    (∑ x ∈ pool D (periodSize T*k), f x * bundle (periodSize T) (tileFee T u₀ u₁ u₂) k x) =
      (∑ x ∈ pool D (periodSize T*k), f x) * u₂^k := by
  induction k generalizing f with
  | zero => simp [bundle]
  | succ k ih =>
    rw [unroll_tile,Nat.mul_succ,add_comm,divide_pool]
    have j (p : Stamp) :
        (∑ q ∈ pool D (periodSize T*k), f (p ++ q) * bundle (periodSize T) (tileFee T u₀ u₁ u₂) k q) =
        (∑ q ∈ pool D (periodSize T*k), f (p ++ q)) * u₂^k := by
      apply ih (fun q => f (p ++ q))
      intro x y
      simpa only [List.append_assoc] using m (p ++ x) y
    let F := fun p => ∑ q ∈ pool D (periodSize T*k), f (p ++ q)
    have b : F (leftRow T) * u₀ + F (rightRow T) * u₁ = (F (leftRow T) + F (rightRow T)) * u₂ := by
      unfold F
      rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun q _ => m [] q)
    calc
      _ = (∑ p ∈ pool D (periodSize T), F p * tileFee T u₀ u₁ u₂ p) * u₂^k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [j,mul_right_comm]
      _ = _ := by rw [price_tile d F b,mul_assoc,←pow_succ']

def measured (w : Stamp → ℕ) (p : Stamp) := amount p * w p
def meter (T : Shape) (k : ℕ) (p : Stamp) := bundle (periodSize T) (tileFee T 6 3 5) k p

def SwapBlind (T : Shape) (w : Stamp → ℕ) : Prop :=
  ∀ p q : Stamp, w (p ++ leftRow T ++ q) = w (p ++ rightRow T ++ q)

theorem meter_mean (d : periodSize T ≤ D) (w : Stamp → ℕ) (s : SwapBlind T w) (k : ℕ) :
    (∑ p ∈ pool D (periodSize T*k), measured w p * meter T k p) =
    (∑ p ∈ pool D (periodSize T*k), measured w p) * 5^k := by
  apply exact_tile_fee d (measured w) k
  intro p q
  rw [measured,measured,unequal_local,s p q]
  ring

end Canopy

end Xinghan.Plane
