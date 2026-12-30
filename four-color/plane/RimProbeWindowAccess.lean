import RimProbeWindowHall

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable {a d m : I} {L : I → Prop} {p : I → Bool}

variable [Fintype I] [Fintype V]

theorem window_bound (z : diskOrderOn E u) (m : Flexible E T) (b : Bool)
    (lo : ∀ w, a ≤ w) (hi : ∀ w, w ≤ d) (t : twoTurns (lane b ∘ w)) :
    weightAt u T w ≤ ((T.filter (fun f => windowPeer b a d w (f ∘ u))).card:ℤ) := by
  have k := window_hall z m b lo hi (· = w) (windowPeer b a d w)
    (by rintro _ rfl; exact t) (by rintro _ _ rfl h; exact h)
  exact Int.ofNat_le.mpr k

theorem window_access (z : diskOrderOn E u) (m : Flexible E T)
    (lo : ∀ w, a ≤ w) (hi : ∀ w, w ≤ d)
    (v : f ∈ T) (t : twoTurns (lane b ∘ f ∘ u)) :
    ∃ g ∈ T, windowPeer b a d (f ∘ u) (g ∘ u) ∧
      lane b ∘ g = lane b ∘ f ∧ g (u a) = f (u a) ∧ g (u d) = f (u d) := by
  let p := lane b ∘ f
  have q := by_lane z m b p
  have h : f ∈ subtable b T p := by simp [subtable,p,v]
  obtain ⟨U,j,k⟩ := one_window q lo hi h t
  let g := moveAll b (sameChain E p) u (live I) (· ∈ U) f
  have e : g ∈ subtable b T p := move_stays q k f h
  have c : g ∈ T ∧ lane b ∘ g = p := by
    simpa only [subtable,Finset.mem_filter] using e
  have l : g ∘ u = untilAt b (· ∈ U) (f ∘ u) := inner_move q k f
  refine ⟨g,c.1,⟨U,j,l.symm⟩,c.2,?_,?_⟩
  · simpa only [comp_apply,untilAt,ite_eq_right j.first] using congrFun l a
  simpa only [comp_apply,untilAt,ite_eq_right j.last] using congrFun l d

end Frontier

end Xinghan.Plane
