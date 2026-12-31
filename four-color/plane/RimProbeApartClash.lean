import RimProbeApartClass

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

variable {d₁ d₂ : S → Hue} {W : S → Prop} {F H B : Finset S}

variable {T : Prop} {P : S ⊕ S → Prop} {p₀ p₁ : S ⊕ S}

variable {v₀ : V} {p : Fin 5 → V} {a₁ b₁ c₁ d₃ : Fin 5}
variable {f g : ↥(S.erase v₀) → Hue}

variable [Fintype V]

theorem FullFan.tail_or_fill (h : FullFan R v₀ p) (m : Neighbours R)
    (s : CoversNames R S) (d : Drawn R)
    (a : edgeLegal (arcPorts R (S.erase v₀)) f) (b : edgeLegal (arcPorts R (S.erase v₀)) g)
    (e : heldTail (h.portRing m s) f g) :
    CanUse R Quad ∨ ∃ w ∈ edits f g, ∀ i, w ≠ h.portRing m s i := by
  rcases h.locked_or_fill m s a with y|l
  · exact .inl y
  rcases h.locked_or_fill m s b with y|k
  · exact .inl y
  exact .inr (h.thread_moves m s d l k (h.port_cycle m s _ (legalPanel.mem.mpr a))
    (h.port_cycle m s _ (legalPanel.mem.mpr b)) e)

omit [Fintype V] in
lemma FullFan.port_inj (h : FullFan R v₀ p) (m : Neighbours R)
    (s : CoversNames R S) : Injective (h.portRing m s) :=
  fun _ _ e => h.inj (congrArg Subtype.val e)

omit [Fintype V] in
lemma FullFan.port_shift (h : FullFan R v₀ p) (m : Neighbours R)
    (s : CoversNames R S) (i j : Fin 5) :
    (h.rotate_five i).portRing m s j = h.portRing m s (i+j) := rfl

end Frontier

end Xinghan.Plane
