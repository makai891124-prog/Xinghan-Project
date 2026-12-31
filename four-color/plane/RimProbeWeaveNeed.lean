import RimProbeWeaveOdd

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

/-- Refill exactly one palette on its induced subgraph. No
    compatibility with the original colouring is required there,
    except that originally proper edges must stay proper. -/
structure panelFill (R : V → V → Prop) (z : S → Hue) (I : Finset Hue) (f : S → Hue) :
    Prop where
  inside : ∀ i, z i ∈ I → f i ∈ I
  proper : ∀ i j : S, R i j → z i ∈ I → z j ∈ I → z i ≠ z j → f i ≠ f j

lemma panelFill.old (R : V → V → Prop) (z : S → Hue) (I : Finset Hue) :
    panelFill R z I z := ⟨fun _ h => h,fun _ _ _ _ _ h => h⟩

def refillPanel (z : S → Hue) (I : Finset Hue) (f : S → Hue) : S → Hue :=
  fun i => if z i ∈ I then f i else z i

lemma refillPanel.inside (b : z i ∈ I) (f : S → Hue) :
    refillPanel z I f i = f i := ite_eq_left b

lemma refillPanel.outside (b : z i ∉ I) (f : S → Hue) :
    refillPanel z I f i = z i := ite_eq_right b

theorem panelFill.preserves (k : panelFill R z I f) (h : R i j) (d : z i ≠ z j) :
    refillPanel z I f i ≠ refillPanel z I f j := by
  by_cases a : z i ∈ I
  · rw [refillPanel.inside a]
    by_cases b : z j ∈ I
    · rw [refillPanel.inside b]
      exact k.proper i j h a b d
    rw [refillPanel.outside b]
    exact fun r => b (r ▸ k.inside i a)
  rw [refillPanel.outside a]
  by_cases b : z j ∈ I
  · rw [refillPanel.inside b]
    exact fun r => a (r.symm ▸ k.inside j b)
  rw [refillPanel.outside b]
  exact d
end Frontier

end Xinghan.Plane
