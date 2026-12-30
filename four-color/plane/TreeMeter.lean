import TreeMean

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


lemma tile_square (T : Shape) (p : Stamp) (a b c : ℕ) :
    (tileFee T a b c p)^2 = tileFee T (a^2) (b^2) (c^2) p := by
  unfold tileFee
  split_ifs <;> rfl

lemma bundle_square (T : Shape) (p : Stamp) (a b c k m : ℕ) :
    (bundle m (tileFee T a b c) k p)^2 = bundle m (tileFee T (a^2) (b^2) (c^2)) k p := by
  induction k generalizing p with
  | zero => simp [bundle]
  | succ k ih => rw [bundle,mul_pow,tile_square,ih,bundle]

lemma tile_coins (d : periodSize T ≤ D) :
    coins D (leftRow T) = 4 * unitSize D ^ periodSize T ∧
    coins D (rightRow T) = 4 * unitSize D ^ periodSize T := by
  obtain ⟨x,y,z⟩ := four_lengths T
  change deg (LL T) + 1 = periodSize T at x
  have h : deg (LL T) ≤ D+1 := by omega
  rw [←x]
  exact ⟨coin_pair y h,coin_pair z h⟩

lemma meter_loss (d : periodSize T ≤ D) :
    (∑ p ∈ pool D (periodSize T), coins D p * tileFee T (6^2) (3^2) (5^2) p) ≤
    (25 * 16^periodSize T - 20) * unitSize D ^ periodSize T := by
  have h := pool_bound D (periodSize T)
  rw [bank,sum_tiles d, (tile_coins d).1,(tile_coins d).2,mul_pow] at h
  rw [price_tiles d,(tile_coins d).1,(tile_coins d).2,Nat.sub_mul,mul_assoc 25]
  norm_num
  omega

lemma tiles_cost (T : Shape) (D k : ℕ) (r : Stamp → ℕ) :
    (∑ p ∈ pool D (periodSize T*k), coins D p * bundle (periodSize T) r k p) =
      (∑ p ∈ pool D (periodSize T), coins D p * r p)^k := by
  induction k with
  | zero => simp [pool,bundle,coins,price]
  | succ k i =>
    rw [unroll_tile,pow_succ,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    have e : (∑ q ∈ pool D (periodSize T*k), coins D (p ++ q) * bundle (periodSize T) r k q) =
        coins D p * (∑ p ∈ pool D (periodSize T), coins D p * r p)^k := by
      rw [←i,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [coins_join,mul_assoc]
    rw [e]
    ring

lemma meter_cost (d : periodSize T ≤ D) (k : ℕ) :
    (∑ p ∈ pool D (periodSize T*k), coins D p * (meter T k p)^2) ≤
    (25 * 16^periodSize T - 20)^k * unitSize D ^ (periodSize T*k) := by
  simp only [meter,bundle_square]
  rw [tiles_cost,pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (meter_loss d) k

end Canopy

end Xinghan.Plane
