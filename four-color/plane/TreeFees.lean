import TreeWide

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

def bundle (m : ℕ) (r : Stamp → ℕ) : ℕ → Stamp → ℕ
  | 0,_ => 1
  | k+1,p => r (p.take m) * bundle m r k (p.drop m)

lemma bundle_cons (r : Stamp → ℕ) (k : ℕ) (h : p.length = m) (q : Stamp) :
    bundle m r (k+1) (p ++ q) = r p * bundle m r k q := by
  rw [bundle,←h,List.take_left,List.drop_left]

def tileFee (T : Shape) (a b c : ℕ) (p : Stamp) : ℕ :=
  if p = leftRow T then a else if p = rightRow T then b else c

lemma in_both_tiles (d : periodSize T ≤ D) :
    leftRow T ∈ pool D (periodSize T) ∧ rightRow T ∈ pool D (periodSize T) := by
  obtain ⟨x,y,z⟩ := four_lengths T
  change deg (LL T) + 1 = periodSize T at x
  have h : deg (LL T) ≤ D+1 := by omega
  exact ⟨in_pool.mpr ⟨bounded_pair y h,(paired_len y).trans x⟩,
    in_pool.mpr ⟨bounded_pair z h,(paired_len z).trans x⟩⟩

def restTiles (T : Shape) (D : ℕ) := ((pool D (periodSize T)).erase (leftRow T)).erase (rightRow T)

lemma sum_tiles (d : periodSize T ≤ D) (f : Stamp → ℕ) :
    (∑ x ∈ pool D (periodSize T), f x) =
      (∑ x ∈ restTiles T D, f x) + f (rightRow T) + f (leftRow T) := by
  obtain ⟨h,k⟩ := in_both_tiles d
  rw [restTiles,Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨(pair_diff T).symm,k⟩),
    Finset.sum_erase_add _ _ h]

lemma price_tiles (d : periodSize T ≤ D) (f : Stamp → ℕ) (a b c : ℕ) :
    (∑ x ∈ pool D (periodSize T), f x * tileFee T a b c x) =
      (∑ x ∈ restTiles T D, f x) * c + f (rightRow T) * b + f (leftRow T) * a := by
  have r (x) (h : x ∈ restTiles T D) : tileFee T a b c x = c := by
    obtain ⟨i,k⟩ := Finset.mem_erase.mp h
    simp [tileFee,i,(Finset.mem_erase.mp k).1]
  rw [sum_tiles d,Finset.sum_mul]
  rw [show tileFee T a b c (rightRow T) = b by simp [tileFee,(pair_diff T).symm],
      show tileFee T a b c (leftRow T) = a by simp [tileFee]]
  congr 2
  exact Finset.sum_congr rfl (fun x h => congrArg (f x * ·) (r x h))

lemma price_tile (d : periodSize T ≤ D) (f : Stamp → ℕ)
    (m : f (leftRow T) * u₀ + f (rightRow T) * u₁ = (f (leftRow T) + f (rightRow T)) * u₂) :
    (∑ x ∈ pool D (periodSize T), f x * tileFee T u₀ u₁ u₂ x) =
    (∑ x ∈ pool D (periodSize T), f x) * u₂ := by
  rw [price_tiles d,sum_tiles d,add_assoc,add_comm (f (rightRow T) * _),m,
    add_assoc,add_comm (f (rightRow T)),←add_mul]

end Canopy

end Xinghan.Plane
