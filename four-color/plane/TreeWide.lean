import TreePermutation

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


lemma one_zip (s t : List ℕ) : (s.zip t).drop 1 = (s.drop 1).zip (t.drop 1) := by
  cases s <;> cases t <;> simp

lemma tile_tail (T : Shape) (i j : ℕ) :
    (tile T i j).drop 1 = (tile T 0 0).drop 1 := by
  rw [tile,tile,one_zip,one_zip,drop_head T i 0 (by decide),drop_head T j 0 (by decide)]

def traceState (n : ℕ) (p : Stamp) : ℕ × Stamp :=
  (p.length % (n+1),p.reverse.take n)

lemma tile_state (T : Shape) (p : Stamp) (i j : ℕ) :
    traceState (deg T) (p ++ tile T i j) =
      (p.length % (deg T+1), ((tile T 0 0).drop 1).reverse) := by
  have v : deg T ≤ (tile T i j).reverse.length := by rw [List.length_reverse,tile_len]; omega
  rw [traceState,List.length_append,tile_len,Nat.add_mod_right,List.reverse_append,
      List.take_append_of_le_length v,List.take_reverse,tile_len,show deg T + 1 - deg T = 1 by omega,
      tile_tail]

/-- Successive multiplicative observations can depend on the preceding
    n columns and phase modulo n+1. No cancellation or positivity required. -/
def ReadsLocally (n : ℕ) (w : Stamp → ℕ) : Prop :=
  ∃ K : (ℕ × Stamp) → Stamp → ℕ, ∀ p q : Stamp,
    w (p ++ q) = w p * K (traceState n p) q

theorem locally_equal (T : Shape) (p q : Stamp) (w : Stamp → ℕ) (s : ReadsLocally (deg T) w) :
    w (p ++ leftRow T ++ q) = w (p ++ rightRow T ++ q) := by
  obtain ⟨h,g⟩ := four_codes T
  obtain ⟨K,d⟩ := s
  rw [h,g]
  simp only [←List.append_assoc,d,tile_state,List.length_append,tile_len,Nat.add_mod_right]
  ring

end Canopy

end Xinghan.Plane
