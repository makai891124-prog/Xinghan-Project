import RimProbeGridNoThird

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
variable {I J H : Finset Hue} {r s : Hue}
variable {F : Finset S} {j₀ : S × S}

/-- With both endpoints distinguished, equality to the first
    boundary letter flips on every step of a walk in their neighbourhood. -/
theorem isolatedPair.flip (m : Neighbours R) (d : isolatedPair R z x y)
    (f : nearEnds R x y i) (g : nearEnds R x y j)
    (h : nearEnds R x y w) (u : R i j) : (z j = z w ↔ z i ≠ z w) := by
  have t := (arcPorts.proper m).mp d.legal
  have l := t _ _ u
  obtain ⟨p,q⟩ := d.ring m f
  obtain ⟨b,c⟩ := d.ring m g
  obtain ⟨e,v⟩ := d.ring m h
  constructor
  · exact fun k a => l (a.trans k.symm)
  intro k
  have a := hue_in_four (t _ _ d.link) p b q c l (z w)
  exact ((a.resolve_left (Ne.symm e)).resolve_left (Ne.symm v) |>.resolve_left (Ne.symm k)).symm

structure nearStrip (R : V → V → Prop) (x y : S) (w : ℕ → S) (n : ℕ) : Prop where
  site : ∀ i ≤ n, nearEnds R x y (w i)
  step : ∀ i < n, R (w i) (w (i+1))
end Frontier

end Xinghan.Plane
