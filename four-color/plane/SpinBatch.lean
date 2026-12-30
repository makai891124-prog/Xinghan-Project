import SpinLine

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {a b : Bool} {J : I → Prop} {w : I → Hue}

variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T U : Tables V} {f : V → Hue} {p : V → Bool} {t : List I}

/-- Switching any union of entire components meeting only active positions
    permutes the given family. -/
structure Batch (b : Bool) (A : V → V → Prop) (u : I → V) (J : I → Prop)
    (T : Tables V) : Prop where
  eqv : Equivalence A
  disk : DiskOrder (pullDisk A u)
  closed : whole (pullDisk A u) J
  agree : ∀ f ∈ T, ∀ ⦃v w⦄, A v w → lane b (f v) = lane b (f w)
  stable : ∀ L, whole A L → (∀ i, L (u i) → J i) →
    ∀ f ∈ T, untilAt b L f ∈ T

lemma inverse_until {D : Type} (b : Bool) (L : D → Prop) (w : D → Hue) :
    untilAt b L (untilAt b L w) = w := by
  funext i
  by_cases h : L i <;> simp [untilAt,h,invert_twice]

def moveAll (b : Bool) (A : V → V → Prop) (u : I → V) (J S : I → Prop) :=
  untilAt b (liftDisk A u (fun i => S i ∧ J i))

lemma move_stays (z : Batch b A u J T) {S : I → Prop} (w : whole (pullDisk A u) S) :
    ∀ f ∈ T, moveAll b A u J S f ∈ T := by
  have q : whole (pullDisk A u) (fun i => S i ∧ J i) :=
    fun _ _ r m => ⟨w r m.1,z.closed r m.2⟩
  exact z.stable _ (lift_whole z.eqv) (fun i e => ((lift_here z.eqv q i).mp e).2)

lemma moves_here (z : Batch b A u J T) {S : I → Prop} (w : whole (pullDisk A u) S)
    (f : V → Hue) (i : I) (m : J i) :
    moveAll b A u J S f (u i) = untilAt b S (f ∘ u) i := by
  have q : whole (pullDisk A u) (fun i => S i ∧ J i) :=
    fun _ _ r k => ⟨w r k.1,z.closed r k.2⟩
  simp only [moveAll,untilAt,lift_here z.eqv q i,m,and_true,comp_apply]

omit [LinearOrder I] in
lemma moves_lane (b : Bool) (A : V → V → Prop) (u : I → V) (J S : I → Prop)
    (f : V → Hue) (v : V) :
    lane b (moveAll b A u J S f v) = lane b (f v) := by
  unfold moveAll untilAt
  split <;> simp [lane_invert]

lemma flip_total (z : Batch b A u J T) (t : List I) :
    (∑ f ∈ T, line J t (invert b ∘ f ∘ u)) = ∑ f ∈ T, line J t (f ∘ u) := by
  have h : whole (pullDisk A u) (fun _ => True) := fun _ _ _ _ => trivial
  have r := move_stays z h
  apply Finset.sum_nbij' _ _ r r (fun f _ => inverse_until _ _ _) (fun f _ => inverse_until _ _ _)
  intro f _
  apply line_congr
  intro i _ m
  simp [moves_here z h f i m,untilAt]

end Spin

end Xinghan.Plane
