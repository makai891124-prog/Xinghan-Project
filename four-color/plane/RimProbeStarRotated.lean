import RimProbeStarNatural

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

open Canopy

lemma full_pattern (a : goodWord w₁) (b : Surjective w₁) :
    ∃ (s : Fin 5) (σ : Hue ≃ Hue), ringShift w₁ s = σ ∘ lockB := by
  obtain ⟨s,h⟩ := some_spot a
  let g := ringShift w₁ s
  have e : g 1 = g 3 := by
    change w₁ (s + 1) = w₁ (s + 3)
    have u : ∀ k : Fin 5, k+3 = nxt (nxt (nxt k)) := by decide
    rw [u]
    exact h
  let τ := palette (g 1) (g 0) (g 2) (g 4)
  have y : g = τ ∘ lockB := by
    funext i
    match i with
    | 0 | 1 | 2 | 4 => rfl
    | 3 => exact e.symm
  have t : Surjective τ := by
    intro c
    obtain ⟨i,q⟩ := b c
    refine ⟨lockB (i-s),?_⟩
    have r : g (i-s) = w₁ i := by simp [g,ringShift]
    exact (congrFun y (i-s)).symm.trans (r.trans q)
  exact ⟨s,Equiv.ofBijective τ ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨t,rfl⟩),y⟩

theorem Across.backshift (s : Fin 5)
    (d : Across E (ringShift p s) T (ringShift w₁ s) (ringShift w₁ s)
      (edgeFlip (ringShift w₁ s))) : Across E p T w₁ w₁ (edgeFlip w₁) := by
  obtain ⟨F,t,h⟩ := d
  refine ⟨F,t,fun f m q => ?_⟩
  obtain ⟨u,b,y⟩ := h _ m (congrArg (fun a => ringShift a s) q)
  refine ⟨u,shift_one_to_one s b,fun i v g => ?_⟩
  have e : s+(i-s) = i := by simp
  have a : s+(i-s+1) = i+1 := by rw [← add_assoc,e]
  have x : overEdge E (ringShift p s) (i-s) v := by
    simpa only [overEdge,ringShift,e,a] using g
  simpa only [edgeFlip,ringShift,e,a] using y _ v x

end Frontier

end Xinghan.Plane
