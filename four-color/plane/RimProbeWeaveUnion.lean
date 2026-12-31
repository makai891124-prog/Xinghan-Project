import RimProbeWeaveNeed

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

variable {I : Finset Hue} {f g : S → Hue}

theorem panelFill.refill (m : Neighbours R) (s : CoversNames R S)
    (p : soloPaint R z x y) (k : panelFill R z I f) :
    CanUse R Quad ∨ soloPaint R (refillPanel z I f) x y := by
  have l : ∀ i j : S, R i j → refillPanel z I f i = refillPanel z I f j →
      (i = x ∧ j = y) ∨ (i = y ∧ j = x) :=
    fun i j h r => p.all i j h (by_contra (fun d => k.preserves h d r))
  by_cases d : refillPanel z I f x = refillPanel z I f y
  · exact .inr ⟨p.link,d,l⟩
  left
  refine (arcPorts.palette m s).mp ⟨refillPanel z I f,legalPanel.mem.mpr ((arcPorts.proper m).mpr ?_)⟩
  intro i j h r
  rcases l i j h r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact d r
  exact d r.symm

theorem panelFill.distinct (k : panelFill R z I f) (l : panelFill R t I g)
    (a : z x ≠ t u) (b : z x ∉ I ∨ t u ∉ I) :
    refillPanel z I f x ≠ refillPanel t I g u := by
  by_cases c : z x ∈ I
  · have e := b.resolve_left (not_not.mpr c)
    rw [refillPanel.inside c,refillPanel.outside e]
    exact fun r => e (r ▸ k.inside x c)
  rw [refillPanel.outside c]
  by_cases d : t u ∈ I
  · rw [refillPanel.inside d]
    exact fun r => c (r.symm ▸ l.inside u d)
  rw [refillPanel.outside d]
  exact a
end Frontier

end Xinghan.Plane
