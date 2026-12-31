import RimProbeWeaveCut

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

variable {J : S → Prop} {C : Finset S}

lemma winSites.routed (z t : S → Hue) (σ : Hue → Hue) (U W : S → Prop) :
    let B := winSites z t σ U W
    let C := paySites z t σ
    let P := Sum.elim U W
    B ⊆ readyAt (B ∪ C) (launch C U) P \ reachedAt (B ∪ C) (receive C U) P := by
  intro B C P i k
  have q : i ∉ C := (as_bids z t σ U W).away k
  have h : (U i ∧ ¬ W i) ∨ (W i ∧ ¬ U i) :=
    (mem.mp k).2.imp (fun e => ⟨e.1,e.2.1⟩) (fun e => ⟨e.1,e.2.1⟩)
  refine Finset.mem_sdiff.mpr ⟨readyAt.mem.mpr ⟨Finset.mem_union_left _ k,?_⟩,?_⟩
  · rintro a (⟨rfl,u⟩|⟨rfl,u⟩)
    · exact u.resolve_left q
    exact (h.resolve_left (fun e => (u.resolve_left q) e.1)).1
  intro r
  obtain ⟨_,a,d,y⟩ := reachedAt.mem.mp r
  rcases d with ⟨rfl,u⟩|⟨rfl,u⟩
  · exact (h.resolve_right (fun e => e.2 (u.resolve_left q))).2 y
  exact (u.resolve_left q) y
end Frontier

end Xinghan.Plane
