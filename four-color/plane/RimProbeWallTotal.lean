import RimProbeWallThird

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

omit [Fintype V] in
theorem loneChoice.max (h : cutBound E t) (d : E.card = 3*t) (a : loneChoice E z x) :
    maximalBits E t x := by
  obtain ⟨y,q⟩ := a.flip
  exact ((h.triple d x y).mp q).1

def loneSet (E : Finset (V × V)) (z : V → Bool) :=
  Finset.univ.filter (loneChoice E z)

lemma loneSet.mem : x ∈ loneSet E z ↔ loneChoice E z x := by simp [loneSet]

theorem cutWall.sum (h : cutBound E t) (d : E.card = 3*t) (k : (cutWall E z).card = 5) :
    (legalPanel E).card = 3 * ∑ x ∈ loneSet E z, (fixedRows E x).card := by
  rw [cutWall.votes h d k,wallCount,loneSet,Finset.sum_filter]
  simp only [wallErrors.count]

theorem cutWall.detect (h : cutBound E t) (d : E.card = 3*t) (k : (cutWall E z).card = 5) :
    (legalPanel E).Nonempty ↔ (loneSet E z).Nonempty := by
  constructor
  · intro a
    by_contra b
    have m := Finset.card_pos.mpr a
    rw [cutWall.sum h d k,Finset.not_nonempty_iff_eq_empty.mp b,Finset.sum_empty,mul_zero] at m
    exact Nat.lt_irrefl _ m
  rintro ⟨x,v⟩
  obtain ⟨y,g⟩ := (loneSet.mem.mp v).flip
  exact ⟨_,legalPanel.mem.mpr g⟩

end Frontier

end Xinghan.Plane
