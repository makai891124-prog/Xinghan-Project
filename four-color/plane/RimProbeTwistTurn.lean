import RimProbeForceNested

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

omit [LinearOrder I] in
lemma undo_read (b : Bool) (D : I → Prop) (a w : I → Hue) :
    untilAt b D a = w ↔ a = untilAt b D w := by
  constructor
  · rintro rfl
    exact (inverse_until _ _ _).symm
  rintro rfl
  exact inverse_until _ _ _

/-- Moving from just after i to just before the next visit to its block
    changes the selected prefix by a union of whole components. -/
lemma turn_twist (z : Batch b A u (live I) T) (r : Turn (pullDisk A u) i j)
    (f : V → Hue) :
    untilAt b (· < j) (moveAll b A u (live I) (betweenTurns i j) f ∘ u) =
      untilAt b (· ≤ i) (f ∘ u) := by
  have q := bridge_blocks z.disk r
  funext k
  simp only [untilAt,comp_apply,moves_here z q f k trivial]
  by_cases a : k ≤ i <;> by_cases d : k < j <;>
    simp [betweenTurns,a,d,invert_twice]

def requestAt (b : Bool) (s : Bool → ℤ) (u : I → V) (w : I → Hue)
    (i : I) (D : I → Prop) (f : V → Hue) :=
  if untilAt b D (f ∘ u) = w then s (lane b (f (u i))) else 0

theorem request_turn (z : Batch b A u (live I) T) (r : Turn (pullDisk A u) i j)
    (s : Bool → ℤ) (w : I → Hue) :
    (∑ f ∈ T, requestAt b s u w i (· ≤ i) f) =
      ∑ f ∈ T, requestAt b s u w j (· < j) f := by
  have e := move_stays z (bridge_blocks z.disk r)
  apply Finset.sum_nbij' _ _ e e (fun _ _ => inverse_until _ _ _) (fun _ _ => inverse_until _ _ _)
  intro f m
  have a := turn_same r
  rw [requestAt,requestAt,turn_twist z r,moves_lane,z.agree _ m a]

end Frontier

end Xinghan.Plane
