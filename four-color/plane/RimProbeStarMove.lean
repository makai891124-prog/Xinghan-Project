import RimProbeTwoPosts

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

def onStar (E : Finset (V × V)) (x : V) (f g : V → Hue) : Prop :=
  f x = g x ∧ ∀ y, viaEdges E x y → f y = g y

def sideMove (E : Finset (V × V)) (u : I → V) (Z : I → Prop) (f : V → Hue) :=
  moveAll false (sameChain E (firstMap f)) u (live I) Z f

omit [Fintype I] [LinearOrder I] in
lemma sideUndo (E : Finset (V × V)) (u : I → V) (Z : I → Prop) :
    Involutive (sideMove E u Z) := by
  intro f
  have t : firstMap (sideMove E u Z f) = firstMap f := funext (moves_lane false (sameChain E (firstMap f)) u (live I) Z f)
  unfold sideMove at t ⊢
  rw [t]
  exact inverse_until _ _ _

omit [Fintype I] in
/-- An outside site in the switched lane and every one of its
    neighbours, even those off the boundary, keep their actual colours. -/
lemma star_unchanged (d : Batch false (sameChain E (firstMap f)) u (live I) T)
    (a : whole (pullDisk (sameChain E (firstMap f)) u) Z)
    (b : ∀ r, Z r → (f (u r)).1 = false) (c : ¬ Z k)
    (e : (f (u k)).1 = false) :
    onStar E (u k) f (sideMove E u Z f) := by
  let A := sameChain E (firstMap f)
  let L := liftDisk A u (fun r => Z r ∧ live I r)
  have h : whole (pullDisk A u) (fun r => Z r ∧ live I r) :=
    fun _ _ t v => ⟨a t v.1,trivial⟩
  have q : ¬L (u k) := fun t => c ((lift_here d.eqv h k).mp t).1
  have m (v) (x : ¬L v) : f v = sideMove E u Z f v := by
    change f v = untilAt false L f v
    rw [untilAt,ite_eq_right x]
  refine ⟨m _ q,fun v w => m v ?_⟩
  rintro ⟨j,t,r⟩
  have g : A (u k) v := by
    apply connect_of_rel
    exact edge_same.mpr ⟨w,e.trans ((b j t.1).symm.trans (chain_value (p := firstMap f) r))⟩
  exact q ⟨j,t,d.eqv.trans r (d.eqv.symm g)⟩

end Frontier

end Xinghan.Plane
