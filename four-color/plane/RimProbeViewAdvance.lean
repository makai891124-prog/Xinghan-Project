import RimProbeViews

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

variable {y : Fin 5 → V} {β γ : Fin 5 → Bool} {s r : Fin 5}

open Canopy

theorem FiveViews.advance (h : FiveViews E p y T) (s : Fin 5) (β : Fin 5 → Bool) :
    ∃ F : (V → Hue) → V → Hue, Injective F ∧
      ∀ f ∈ orbitRows T p y s β, F f ∈ orbitRows T p y (s+2) (oppositeBits β) := by
  have z := h.sealed s
  obtain ⟨F,t,u⟩ := z.turn0.trans (z.paint backName)
  refine ⟨F,t,fun f m => ?_⟩
  obtain ⟨d,b,g⟩ := orbit_mem.mp m
  have e : f ∘ ringShift p s = lockB := funext b
  obtain ⟨a,v,j⟩ := u _ d e
  refine orbit_mem.mpr ⟨a,fun i => ?_,fun i => ?_⟩
  · rw [add_assoc]
    exact (congrFun v (2+i)).trans (backName_turn i)
  have n := j _ _ (h.near s (2+i))
  simp only [comp_apply,ringShift,g] at n
  rw [add_assoc,n]
  exact sideHue_turn _ _

theorem FiveViews.two_le (h : FiveViews E p y T) (s : Fin 5) (β : Fin 5 → Bool) :
    (orbitRows T p y s β).card ≤ (orbitRows T p y (s+2) β).card := by
  rw [h.opposite (s+2) β]
  obtain ⟨F,t,u⟩ := h.advance s β
  exact Finset.card_le_card_of_injOn F (fun ⦃_⦄ => u _) (fun _ _ _ _ e => t e)

theorem FiveViews.same (h : FiveViews E p y T) (s r : Fin 5) (β : Fin 5 → Bool) :
    (orbitRows T p y s β).card = (orbitRows T p y r β).card := by
  let W := fun i => (orbitRows T p y i β).card
  have t (i) : W i ≤ W (i+2) := h.two_le i _
  have a (i) : W i ≤ W (i+1) := by
    have e : ∀ k : Fin 5, k+2+2+2 = k+1 := by decide
    rw [← e]
    exact (t _).trans ((t _).trans (t _))
  have g (i j) : W i ≤ W j := by
    rcases around_five i j with rfl|rfl|rfl|rfl|rfl
    · exact le_rfl
    · exact a _
    · exact (a _).trans (a _)
    · exact (a _).trans ((a _).trans (a _))
    exact (a _).trans ((a _).trans ((a _).trans (a _)))
  exact le_antisymm (g s r) (g r s)

end Frontier

end Xinghan.Plane
