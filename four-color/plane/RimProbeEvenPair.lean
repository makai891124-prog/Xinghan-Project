import RimProbeEvenCut

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

variable [Fintype V]

def regionFlip (H : Finset (V × V)) (u : Sector H) (i : V) :=
  if sectorAt H i = u then true else false

def regionUnion (H : Finset (V × V)) (U : Finset (Sector H)) (i : V) :=
  if sectorAt H i ∈ U then true else false

theorem regionFlip.fixed (u : Sector (gapEdges E x)) :
    regionFlip (gapEdges E x) u ∈ fixedRows E x := by
  rw [fixedRows.path]
  intro i j a
  have e : sectorAt (gapEdges E x) i = sectorAt (gapEdges E x) j := Quotient.sound a
  simp only [regionFlip,e]

omit [Fintype V] in
lemma regionUnion.step (H : Finset (V × V)) {u : Sector H} {U : Finset (Sector H)}
    (a : u ∉ U) :
    regionUnion H (insert u U) = shadeMix (regionFlip H u) (regionUnion H U) := by
  funext i
  by_cases k : sectorAt H i = u
  · simp [shadeMix,regionUnion,regionFlip,k,a]
  simp [shadeMix,regionUnion,regionFlip,k]

omit [Fintype V] in
theorem regionUnion.even (E H : Finset (V × V))
    (g : ∀ u : Sector H, Even (shadeCount E (regionFlip H u))) (U : Finset (Sector H)) :
    Even (shadeCount E (regionUnion H U)) := by
  induction U using Finset.induction_on with
  | empty => simp [shadeCount,regionUnion]
  | @insert u U h ih =>
    rw [regionUnion.step H h,shadeCount.parity]
    exact iff_of_true (g u) ih

end Frontier

end Xinghan.Plane
