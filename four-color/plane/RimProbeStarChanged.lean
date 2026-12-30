import RimProbeStarMultiple

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable [Fintype I] {Z : I → Prop} {g : V → Hue}

def laneSwap (c : Hue) : Hue := if c.1 = false then invert false c else c

omit [Fintype I] [LinearOrder I] in
theorem star_changed {v : V}
    (b : ∀ r, Z r → (f (u r)).1 = false) (c : Z k)
    (e : closedAt E (u k) v) : sideMove E u Z f v = laneSwap (f v) := by
  let A := sameChain E (firstMap f)
  let L := liftDisk A u (fun r => Z r ∧ live I r)
  have t : L v ↔ (f v).1 = false := by
    refine ⟨?_,fun s => ⟨k,⟨c,trivial⟩,?_⟩⟩
    · rintro ⟨r,m,h⟩
      exact (chain_value (p := firstMap f) h).symm.trans (b r m.1)
    rcases e with rfl|e
    · exact connect_refl _
    apply connect_of_rel
    exact edge_same.mpr ⟨e,(b k c).trans s.symm⟩
  change untilAt false L f v = _
  simp only [untilAt,laneSwap,t]

theorem SealedDisk.closed_move (z : SealedDisk E u T)
    (t : twoPosts i j w) (s : otherArc i j Z) (r : f ∈ T) (e : f ∘ u = w)
    (c : (w k).1 = false) {v : V} (d : closedAt E (u k) v) :
    sideMove E u Z f v = if Z k then laneSwap (f v) else f v := by
  by_cases h : Z k
  · rw [ite_eq_left h]
    apply star_changed _ h d
    exact fun a b => by rw [← comp_apply (f := f) (g := u),e];exact s.off t b
  rw [ite_eq_right h]
  have q := (z.move t s h c r e).2.2
  rcases d with rfl|g
  · exact q.1.symm
  exact (q.2 v g).symm

end Frontier

end Xinghan.Plane
