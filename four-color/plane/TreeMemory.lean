import TreeProfile
import TreeResolution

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


/-- No additivity of the function of the histogram is assumed. -/
def UsesWindows (n : ℕ) (w : Stamp → ℕ) :=
  ∀ p q : Stamp, observation n p = observation n q → w p = w q

theorem observation_blind (w : Stamp → ℕ) (s : UsesWindows (deg T) w) :
    SwapBlind T w := fun p q => s _ _ (same_observation T p q)

theorem memory_limit (n : ℕ) (w : Stamp → ℕ)
    (s : UsesWindows n w ∨ ReadsLocally n w) (h : 0 < k) :
    4 * (adjustedTotal w (8*(n+1)*k))^2 ≤
      (16^(8*(n+1))-4)^k * adjustedSquares w (8*(n+1)*k) := by
  let T := fanL n
  have d : deg T = n := (fan_deg n).1
  have e : periodSize T * 2 = 8 * (n+1) := by rw [periodSize,d]; ring
  rw [←e]
  apply blind_barrier w _ h
  rw [←d] at s
  exact s.elim (observation_blind w) (fun u p q => locally_equal T p q w u)

/-- The scale may be chosen after the window width. Even at that
    scale the rule may be trained separately for every sample length. -/
theorem no_fixed_window (n : ℕ) :
    ¬ (∀ m : ℕ, 0 < m → ∃ (k : ℕ) (w : Stamp → ℕ), 0 < k ∧
      (UsesWindows n w ∨ ReadsLocally n w) ∧
      (16^m-4)^k * adjustedSquares w (m*k) < 4 * (adjustedTotal w (m*k))^2) := by
  intro b
  obtain ⟨k,w,h,s,g⟩ := b (8*(n+1)) (by omega)
  exact (Nat.not_lt_of_le (memory_limit n w s h)) g

end Canopy

end Xinghan.Plane
