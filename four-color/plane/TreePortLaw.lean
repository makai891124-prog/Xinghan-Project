import TreeTwoFlanks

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


/-- A law about the whole family of completions, including empty families. -/
structure PortLaw (n : ℕ) (J : List Digit → Digit → Prop)
    (W₀ : List Digit → Digit → ℤ) : Prop where
  symm : SymmetricPorts J
  nonneg : ∀ x a, 0 ≤ W₀ x a
  support : ∀ x a, 0 < W₀ x a ↔ J x a
  transfer : ∀ u a, u.length = n → rowSign u = sideSign a →
    vary (fun v => W₀ v a) u = changeSlot (W₀ u) a

lemma inner_law (e : width F = deg A + 1) :
    PortLaw F.length (InsideOpen A F) (insideCount A F) :=
  ⟨inside_sym _ _,inside_nn A F,fun _ _ => inside_pos,
    fun _ _ i _ => inside_change e i _⟩

theorem outer_law (h : Seam P A R U F m) :
    PortLaw F.length (OutsideOpen P R) (outsideCount P R m) := by
  refine ⟨outside_sym _ _,outside_nn P R m,fun _ _ => outside_pos h.room,?_⟩
  intro u a e s
  apply outside_change h.room _ _ s
  have k := (seam_degree h).1
  have t := h.room
  omega

theorem four_relation (w : PortLaw 3 J W₀) :
    W₀ [1,0,0] 1 + W₀ [0,0,1] 1 =
      W₀ [0,1,0] 1 + W₀ [0,0,0] 0 := by
  have j := w.transfer [0,0,0] 1 rfl (by decide)
  change 1 * W₀ [1,0,0] 1 + (-1) *
      (1 * W₀ [0,1,0] 1 + (-1) * (1 * W₀ [0,0,1] 1 + (-1) * 0)) =
      1 * W₀ [0,0,0] 0 at j
  omega

lemma alternating_exit (w : PortLaw 3 J W₀) (h : J [0,1,0] 1) :
    J [1,0,0] 1 ∨ J [0,0,1] 1 := by
  have t := four_relation w
  have u := (w.support _ _).mpr h
  have g := w.nonneg [0,0,0] 0
  rw [←w.support,←w.support]
  omega

end Canopy

end Xinghan.Plane
