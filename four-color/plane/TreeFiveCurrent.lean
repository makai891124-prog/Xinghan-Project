import TreeFiveCodes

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

variable {R H Z : Shape} {F Gs Fs Ks : List Shape}
variable {u v y₁ y₂ p q e f g : List Digit} {d : Digit}

variable {h h' : List Digit → ℤ}

variable {J K : List Digit → Digit → Prop} {W₀ : List Digit → Digit → ℤ}

variable {aa bb cc dd : Fin 5 → Prop} {i₀ : Fin 5}

lemma registers_equal (s : PortLaw 4 J W₀) (i : Fin 5) :
    register5 W₀ i (nxt i) + register5 W₀ i (nxt (nxt (nxt i))) =
      register5 W₀ i (nxt (nxt i)) + register5 W₀ i (nxt (nxt (nxt (nxt i)))) := by
  have points : ∀ u : Fin 5, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by decide
  rcases points i with rfl|rfl|rfl|rfl|rfl
  · have t := s.transfer [2,0,0,0] 0 rfl (by decide)
    change W₀ [2,1,0,0] 0 + W₀ [2,0,0,1] 0 = W₀ [2,0,1,0] 0 + W₀ [2,0,0,0] 1
    change 0 * W₀ [2,0,0,0] 0 + 1 *
      (1 * W₀ [2,1,0,0] 0 + (-1) *
      (1 * W₀ [2,0,1,0] 0 + (-1) *
      (1 * W₀ [2,0,0,1] 0 + (-1) * (0)))) = 1 * W₀ [2,0,0,0] 1 at t
    omega
  · have t := s.transfer [0,2,0,0] 0 rfl (by decide)
    change W₀ [0,2,1,0] 0 + W₀ [0,2,0,0] 1 = W₀ [0,2,0,1] 0 + W₀ [1,2,0,0] 0
    change 1 * W₀ [1,2,0,0] 0 + (-1) * (0 * W₀ [0,2,0,0] 0 + 1 *
      (1 * W₀ [0,2,1,0] 0 + (-1) *
      (1 * W₀ [0,2,0,1] 0 + (-1) * (0)))) = 1 * W₀ [0,2,0,0] 1 at t
    omega
  · have t := s.transfer [0,0,2,0] 0 rfl (by decide)
    change W₀ [0,0,2,1] 0 + W₀ [1,0,2,0] 0 = W₀ [0,0,2,0] 1 + W₀ [0,1,2,0] 0
    change 1 * W₀ [1,0,2,0] 0 + (-1) *
      (1 * W₀ [0,1,2,0] 0 + (-1) * (0 * W₀ [0,0,2,0] 0 + 1 *
      (1 * W₀ [0,0,2,1] 0 + (-1) * (0)))) = 1 * W₀ [0,0,2,0] 1 at t
    omega
  · have t := s.transfer [0,0,0,2] 0 rfl (by decide)
    change W₀ [0,0,0,2] 1 + W₀ [0,1,0,2] 0 = W₀ [1,0,0,2] 0 + W₀ [0,0,1,2] 0
    change 1 * W₀ [1,0,0,2] 0 + (-1) *
      (1 * W₀ [0,1,0,2] 0 + (-1) *
      (1 * W₀ [0,0,1,2] 0 + (-1) * (0 * W₀ [0,0,0,2] 0 + 1 * (0)))) = 1 * W₀ [0,0,0,2] 1 at t
    omega
  · have t := s.transfer [0,0,0,0] 2 rfl (by decide)
    change W₀ [1,0,0,0] 2 + W₀ [0,0,1,0] 2 = W₀ [0,1,0,0] 2 + W₀ [0,0,0,1] 2
    change 1 * W₀ [1,0,0,0] 2 + (-1) *
      (1 * W₀ [0,1,0,0] 2 + (-1) *
      (1 * W₀ [0,0,1,0] 2 + (-1) *
      (1 * W₀ [0,0,0,1] 2 + (-1) * (0)))) = 0 * W₀ [0,0,0,0] 2 at t
    omega

lemma register_or (s : PortLaw 4 J W₀) (i j k : Fin 5) :
    register5 J i j ∨ register5 J i k ↔
    0 < register5 W₀ i j + register5 W₀ i k := by
  rw [←register_pos s,←register_pos s]
  have h := register_nn s i j
  have g := register_nn s i k
  omega

theorem five_current (s : PortLaw 4 J W₀) :
    Circulates (adjacent5 J) (diagonal5 J) := by
  intro i
  unfold adjacent5 diagonal5
  simp only [nxt_cycle]
  rw [register_symm s.symm i (nxt i),
    register_symm s.symm (nxt (nxt (nxt i))) (nxt i),register_or s,register_or s,
    registers_equal s (nxt i),nxt_cycle,add_comm]

end Canopy

end Xinghan.Plane
