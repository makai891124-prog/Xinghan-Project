import PairComplement

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

variable {c d e h l : V} {f : V → Hue}

open Fin.CommRing
variable [Fintype V]

theorem test_both_iff (E J : Finset (V × V)) (c d e l : V) :
    testSum E J (fourSites c d e l) = 0 ↔
    ∀ f, unlike E f → joined J f → fourSites c d e l (readFirst f) = 0 ∧
      fourSites c d e l (secondColumn f) = 0 := by
  rw [zero_test_iff (sites_linear _ _ _ _)]
  constructor
  · intro q f m u
    obtain ⟨s,t⟩ := rows_swap _ _ m u
    exact ⟨q _ m u,q _ s t⟩
  · exact fun t f p u => (t f p u).1

def meetSignal (R : V → V → Prop) (x i a b c d e h j : V) :=
  testSum (allEdges (bothAway R x i)) {(a,j),(a,b),(e,h)} (fourSites c d a a)

lemma meet_zero (r : Neighbours R) (k : TwinSides R x i a b c d e h l) (j : V) :
    meetSignal R x i a b c d e h j = 0 ↔
    ∀ f, exteriorRow R x i a b e h f → f a ≠ f j := by
  rw [meetSignal,test_both_iff]
  have q (f : V → Hue) : joined {(a,j),(a,b),(e,h)} f ↔
      f a = f j ∧ joined {(a,b),(e,h)} f := by simp [joined]
  constructor
  · intro z f m eq
    obtain ⟨w,t⟩ := outer_iff.mp m
    obtain ⟨u,v⟩ := z _ w ((q f).mpr ⟨eq,t⟩)
    exact (exterior_triangle r k m).2.2
      (colour_pair (bit_cancel _ _ _ u) (bit_cancel _ _ _ v))
  · intro z f w t
    obtain ⟨eq,m⟩ := (q f).mp t
    exact False.elim (z f (outer_iff.mpr ⟨w,m⟩) eq)

def threeSignals (R : V → V → Prop) (x i a b c d e h l : V) :=
  sideSignal R x i a b c d e h l + meetSignal R x i a b c d e h e +
    meetSignal R x i a b c d e h l

lemma always_nonneg (R : V → V → Prop) (x i a b c d e h l : V) :
    0 ≤ threeSignals R x i a b c d e h l := by
  unfold threeSignals sideSignal meetSignal
  exact add_nonneg (add_nonneg (test_nonnegative (sites_linear _ _ _ _) _ _)
    (test_nonnegative (sites_linear _ _ _ _) _ _)) (test_nonnegative (sites_linear _ _ _ _) _ _)

end Xinghan.Plane
