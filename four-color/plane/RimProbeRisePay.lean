import RimProbeRisePivot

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

/-- Extend the desired correction of a single colour, keeping the new
    marked colour different from the old one. -/
lemma turn_one_hue {a b c d : Hue} (u : a ≠ c ∨ b ≠ d) :
    ∃ σ : Hue → Hue, Injective σ ∧ σ b = a ∧ c ≠ σ d := by
  let e := Equiv.swap b a
  have h : e b = a := Equiv.swap_apply_left _ _
  by_cases y : c = e d
  · have s : b ≠ d := by
      intro t
      have r := (congrArg e t).trans y.symm
      rw [h] at r
      exact u.elim (fun k => k r) (fun k => k t)
    have g : a ≠ c := fun q => s (e.injective ((h.trans q).trans y))
    have f : ∀ v w : Hue, ∃ q, v ≠ q ∧ w ≠ q := by decide
    obtain ⟨i,j,k⟩ := f a c
    refine ⟨(Equiv.swap c i) ∘ e,(Equiv.swap c i).injective.comp e.injective,?_,?_⟩
    · rw [comp_apply,h,Equiv.swap_apply_of_ne_of_ne g j]
    rw [comp_apply,←y,Equiv.swap_apply_left]
    exact k
  exact ⟨e,e.injective,h,y⟩

theorem closestSolo.to_agreement (m : CriticalNet R S) (p : closestSolo R z t x y x y)
    (a : z x ≠ t x) (k : i ∈ edits z t) (h : z i ≠ z x ∨ t i ≠ t x) :
    ∃ σ : Hue → Hue, Injective σ ∧ σ (t i) = z i ∧ z x ≠ σ (t x) ∧
      ∃ j, z j = t j ∧ connect (stepPaint R t σ) i j := by
  obtain ⟨σ,g,b,d⟩ := turn_one_hue h
  obtain ⟨f,_,q⟩ := p.pay_cycle m a g d
  have u : i ∈ gains z t (σ ∘ t) := gains.mem.mpr ⟨edits.mem.mp k,b.symm⟩
  have v := q ⟨i,u⟩
  exact ⟨σ,g,b,d,_,(gains.mem.mp v.1).2,v.2⟩

end Frontier

end Xinghan.Plane
