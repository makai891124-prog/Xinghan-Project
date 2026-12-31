import RimProbeApartShift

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

theorem FullFan.only_one (h : FullFan R v₀ p) (m : Neighbours R)
    (s : CoversNames R S) (d : Drawn R)
    (a : edgeLegal (arcPorts R (S.erase v₀)) f) (b : edgeLegal (arcPorts R (S.erase v₀)) g)
    (i : Fin 5) (e : f (h.portRing m s i) ≠ g (h.portRing m s i))
    (q : ∀ w, w ≠ h.portRing m s i → f w = g w) :
    CanUse R Quad := by
  have y : ∀ j, i ≠ j → f (h.portRing m s j) = g (h.portRing m s j) :=
    fun _ k => q _ ((h.port_inj m s).ne k.symm)
  rcases h.one_on_rim m s d a b i e y with r|⟨w,j,u⟩
  · exact r
  exact False.elim ((edits.mem.mp j) (q w (u i)))

omit [Fintype V] in
lemma edgeLegal.change (m : Neighbours R) (b : edgeLegal (arcPorts R S) z)
    (i : S) (a : Hue) (q : ∀ j : S, R i j → z j ≠ a) :
    edgeLegal (arcPorts R S) (Function.update z i a) := by
  apply (arcPorts.proper m).mpr
  intro u v e
  by_cases p : u = i
  · subst u
    have r : v ≠ i := fun h => m.diff _ _ e (congrArg Subtype.val h.symm)
    rw [Function.update_self,Function.update_of_ne r]
    exact (q v e).symm
  rw [Function.update_of_ne p]
  by_cases y : v = i
  · subst v
    rw [Function.update_self]
    exact q u (m.back _ _ e)
  rw [Function.update_of_ne y]
  exact (arcPorts.proper m).mp b _ _ e

end Frontier

end Xinghan.Plane
