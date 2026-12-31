import RimProbeApartContact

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

/-- The two walks need not use the same colour record or the same rule. -/
theorem FullFan.threads_meet (h : FullFan R v₀ p) (m : Neighbours R) (s : CoversNames R S)
    (d : Drawn R) (a : a₁ < b₁) (b : b₁ < c₁) (c : c₁ < d₃)
    {L M : ↥(S.erase v₀) → ↥(S.erase v₀) → Prop}
    (l : ∀ i j, L i j → R i j) (k : ∀ i j, M i j → R i j)
    (r : connect L (h.portRing m s a₁) (h.portRing m s c₁))
    (t : connect M (h.portRing m s b₁) (h.portRing m s d₃)) :
    ∃ w, onThread L (h.portRing m s a₁) (h.portRing m s c₁) w ∧
      onThread M (h.portRing m s b₁) (h.portRing m s d₃) w := by
  have u := apex_split (L:=outOf R {v₀}) m d h.toApexRim (fun _ _ e => e.1)
    (fun _ _ e => ⟨fun g => e.2.1 (Finset.mem_singleton.mpr g),
                    fun g => e.2.2 (Finset.mem_singleton.mpr g)⟩) a b c
  by_contra q
  apply u
  refine ⟨_,_,underThread.complete l r,underThread.complete k t,?_⟩
  rintro _ ⟨i,e,h₁⟩ ⟨j,o,h₂⟩
  have f : j = i := Subtype.ext (o.trans e.symm)
  exact q ⟨i,h₁,f ▸ h₂⟩

end Frontier

end Xinghan.Plane
