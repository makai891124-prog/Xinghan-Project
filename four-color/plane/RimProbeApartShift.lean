import RimProbeApartClash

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

/-- The only changed site on the rim can be at any of the five positions. -/
theorem FullFan.one_on_rim (h : FullFan R v₀ p) (m : Neighbours R)
    (s : CoversNames R S) (d : Drawn R)
    (a : edgeLegal (arcPorts R (S.erase v₀)) f) (b : edgeLegal (arcPorts R (S.erase v₀)) g)
    (i : Fin 5) (e : f (h.portRing m s i) ≠ g (h.portRing m s i))
    (q : ∀ j, i ≠ j → f (h.portRing m s j) = g (h.portRing m s j)) :
    CanUse R Quad ∨ ∃ w ∈ edits f g, ∀ j, w ≠ h.portRing m s j := by
  have k : heldTail ((h.rotate_five i).portRing m s) f g := by
    constructor
    · simpa only [h.port_shift,add_zero] using e
    intro j t
    rw [h.port_shift]
    apply q
    exact fun u => t (add_left_cancel (show i+j=i+0 by rw [add_zero];exact u.symm))
  refine ((h.rotate_five i).tail_or_fill m s d a b k).imp_right ?_
  rintro ⟨w,v,t⟩
  refine ⟨w,v,fun j => ?_⟩
  simpa only [h.port_shift,show i+(j-i)=j by simp] using t (j-i)

end Frontier

end Xinghan.Plane
