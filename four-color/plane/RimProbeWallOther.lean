import RimProbeWallPower

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

def otherTip (a : V) (e : V × V) : V := if e.1 = a then e.2 else e.1

lemma cutWall.hub {a : V} (h : e ∈ cutWall E (spotKey a)) :
    e = (a,otherTip a e) ∨ e = (otherTip a e,a) := by
  have q := (cutWall.mem.mp h).2
  by_cases k : e.1 = a
  · exact .inl (Prod.ext k (ite_eq_left k).symm)
  have v : e.2 = a := by
    by_contra p
    simp [spotKey,k,p] at q
  exact .inr (Prod.ext (ite_eq_right k).symm v)

lemma cutWall.other {a : V} (u : singleWall E) (h : e ∈ cutWall E (spotKey a))
    (k : j ∈ cutWall E (spotKey a)) (p : otherTip a e = otherTip a j) : e = j := by
  have g := cutWall.hub h
  rw [p] at g
  rcases g with l|l <;> rcases cutWall.hub k with m|m
  · exact l.trans m.symm
  · have s : j = e.swap := by rw [l]; exact m
    exact (u _ (cutWall.mem.mp h).1 (s ▸ (cutWall.mem.mp k).1)).elim
  · have s : j = e.swap := by rw [l]; exact m
    exact (u _ (cutWall.mem.mp h).1 (s ▸ (cutWall.mem.mp k).1)).elim
  exact l.trans m.symm

end Frontier

end Xinghan.Plane
