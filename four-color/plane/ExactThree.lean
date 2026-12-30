import CollisionTest

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

variable {c d e h l : V} {f : V → Hue}

variable [Fintype V]

theorem three_zero (r : Neighbours R) (k : TwinSides R x i a b c d e h l) :
    threeSignals R x i a b c d e h l = 0 ↔
    ∀ f, exteriorRow R x i a b e h f → sameUnordered f c d e l := by
  have n : 0 ≤ sideSignal R x i a b c d e h l :=
    test_nonnegative (sites_linear _ _ _ _) _ _
  have m (j : V) : 0 ≤ meetSignal R x i a b c d e h j :=
    test_nonnegative (sites_linear _ _ _ _) _ _
  unfold threeSignals
  constructor
  · intro q f p
    have w := m e
    have t := m l
    have s : sideSignal R x i a b c d e h l = 0 := by omega
    have u := (meet_zero r k e).mp (by omega) f p
    have v := (meet_zero r k l).mp (by omega) f p
    obtain ⟨a₁,a₂,d⟩ := exterior_triangle r k p
    obtain ⟨x₁,x₂⟩ := outer_iff.mp p
    obtain ⟨c₁,c₂⟩ := (test_both_iff _ _ _ _ _ _).mp s f x₁ x₂
    exact four_pull a₁ a₂ d u v c₁ c₂
  · intro p
    have a₁ : sideSignal R x i a b c d e h l = 0 :=
      (zero_test_iff (sites_linear _ _ _ _) _ _).mpr
        (fun f m u => pair_zero (p f (outer_iff.mpr ⟨m,u⟩)))
    have a₂ := (meet_zero r k e).mpr (fun f m => (collision_failure r k m (p f m)).1)
    have a₃ := (meet_zero r k l).mpr (fun f m => (collision_failure r k m (p f m)).2)
    rw [a₁,a₂,a₃,add_zero,add_zero]

theorem three_positive (r : Neighbours R) (k : TwinSides R x i a b c d e h l) :
    0 < threeSignals R x i a b c d e h l ↔
    ∃ f, exteriorRow R x i a b e h f ∧ ¬sameUnordered f c d e l := by
  have n := always_nonneg R x i a b c d e h l
  rw [lt_iff_le_and_ne,and_iff_right n,ne_comm,Ne,three_zero r k]
  push Not
  rfl

theorem fill_three (r : Neighbours R) (s : CoversNames R S)
    (k : TwinSides R x i a b c d e h l)
    (m : 0 < threeSignals R x i a b c d e h l) : Boundary.Colorable R := by
  obtain ⟨_,p,q⟩ := (three_positive r k).mp m
  exact Classical.byContradiction fun bad => q (forced_pair r s k p bad)

end Xinghan.Plane
