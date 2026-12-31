import RimProbeWeaveAny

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

/-- Two independently chosen subsets of the same vertex set. Closure
    is required in each layer. The remaining conditions concern only
    the two exceptional edges and the anchor colours. -/
structure pairedMask (R : V → V → Prop) (z t : S → Hue) (x y u v : S)
    (σ : Hue → Hue) (U W : S → Prop) : Prop where
  first : keepsArcs R z (σ ∘ z) U
  second : keepsArcs R t (σ ∘ t) W
  xy : U x ↔ U y
  uv : W u ↔ W v
  forward : σ (z x) = t u → U x → W u
  reverse : σ (t u) = z x → W u → U x

lemma pairedMask.mirror (h : pairedMask R z t x y u v σ U W) :
    pairedMask R t z u v x y σ W U :=
  ⟨h.second,h.first,h.uv,h.xy,h.reverse,h.forward⟩

def recolourOn (z : S → Hue) (σ : Hue → Hue) (U : S → Prop) : S → Hue :=
  copyOn z (σ ∘ z) U

lemma recolourOn.in_set (d : U i) (z : S → Hue) (σ : Hue → Hue) :
    recolourOn z σ U i = σ (z i) := copyOn.in_set d _ _

lemma recolourOn.out_set (d : ¬ U i) (z : S → Hue) (σ : Hue → Hue) :
    recolourOn z σ U i = z i := copyOn.out_set d _ _
end Frontier

end Xinghan.Plane
