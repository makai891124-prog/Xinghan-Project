import RimProbeStarEvery

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

def edgeMask (T : Tables V) (p y : Fin 5 → V) (w r : Fin 5 → Hue) :=
  (holdRim T p w).filter (fun f => f ∘ y = r)

def flipMask (w r : Fin 5 → Hue) (i : Fin 5) := edgeFlip w i (r i)

lemma Across.mask_bound {y : Fin 5 → V}
    (b : Across E p T w₁ w₁ (edgeFlip w₁)) (d : ∀ i, overEdge E p i (y i)) (r : Fin 5 → Hue) :
    (edgeMask T p y w₁ r).card ≤ (edgeMask T p y w₁ (flipMask w₁ r)).card := by
  obtain ⟨F,t,h⟩ := b
  apply Finset.card_le_card_of_injOn F _ (fun _ _ _ _ e => t e)
  intro f m
  obtain ⟨q,g⟩ := Finset.mem_filter.mp m
  obtain ⟨a,e⟩ := Finset.mem_filter.mp q
  obtain ⟨u,i,j⟩ := h _ a e
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨u,i⟩,
    funext fun k => (j _ _ (d k)).trans (congrArg (edgeFlip w₁ k) (congrFun g k))⟩

theorem Across.mask_eq {y : Fin 5 → V}
    (b : Across E p T w₁ w₁ (edgeFlip w₁)) (d : ∀ i, overEdge E p i (y i)) (r : Fin 5 → Hue) :
    (edgeMask T p y w₁ r).card = (edgeMask T p y w₁ (flipMask w₁ r)).card := by
  refine le_antisymm (b.mask_bound d r) ?_
  have e : flipMask w₁ (flipMask w₁ r) = r := funext fun _ => spareFlip_inverse _ _ _
  exact (b.mask_bound d (flipMask w₁ r)).trans_eq (congrArg (fun t => (edgeMask T p y w₁ t).card) e)

end Frontier

end Xinghan.Plane
