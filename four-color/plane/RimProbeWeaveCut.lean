import RimProbeWeaveFlat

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

/-- Every pair of masks yields a closed subset of the base graph,
    where vertical agreements are charged separately. -/
lemma pairedMask.base (h : pairedMask R z t x y u v σ U W) (T : Prop) :
    obeys (baseSheet R z t x y u v σ T) (Sum.elim U W) := by
  intro i j k r
  cases r with
  | first e => exact h.first _ _ k e
  | second e => exact h.second _ _ k e
  | tie₁ => exact h.xy.mp k
  | tie₂ => exact h.xy.mpr k
  | tie₃ => exact h.uv.mp k
  | tie₄ => exact h.uv.mpr k
  | mark₁ e => exact h.forward e k
  | mark₂ e => exact h.reverse e k
  | across e a => exact False.elim (a e)
  | back e a => exact False.elim (a e)

lemma winSites.as_bids (z t : S → Hue) (σ : Hue → Hue) (U W : S → Prop) :
    bids z t σ (winSites z t σ U W) U := by
  intro i d
  obtain ⟨f,r⟩ := mem.mp d
  refine ⟨f,?_,?_⟩
  · intro h
    exact (r.resolve_right (fun k => k.2.1 h)).2.2
  intro h
  exact (r.resolve_left (fun k => h k.1)).2.2
end Frontier

end Xinghan.Plane
