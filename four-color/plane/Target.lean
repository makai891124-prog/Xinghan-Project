import Heawood
import FourColor.Discretize
import FourColor.Finitize

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

variable {D : Type} [Fintype D] {G : Hypermap D}


theorem tait_signs (h : G.PlainCubic) {a : D → Color} (ha : Tait G a) :
    ∃ z, Signs G z := by
  let t := index ∘ a
  let z : D → Digit := fun x => t (G.node x) - t x
  have diff (x : D) : t (G.node x) ≠ t x := by
    intro e
    apply ha.apart x
    rw [← decode_nonzero _ (ha.positive (G.node x)),← decode_nonzero _ (ha.positive x)]
    exact congrArg code e
  refine ⟨z,fun x => sub_ne_zero.mpr (diff x),?_,?_⟩
  · intro x
    refine triple_cycle _ _ _ (diff x).symm (diff (G.node x)).symm ?_
    have d := diff (G.node (G.node x))
    rw [G.cubic_eq h.cubic] at d
    exact d.symm
  · apply (zero_lap G.faceI z).mp
    apply by_labels (fun x u => u - t x) (fun x _ _ e => sub_left_inj.mp e)
    intro x u
    have hzx : z (G.face x) = t x - t (G.face x) := by
      unfold z
      rw [G.plain_eq' h.plain]
      simp only [t,comp_apply,ha.crosses]
    unfold retreat
    rw [hzx,← sub_add_eq_sub_sub,sub_add_cancel]

theorem signs_iff (hp : G.Planar) (h : G.PlainCubic) :
    (∃ z, Signs G z) ↔ G.FourColorable := by
  rw [tait_iff hp h]
  constructor
  · rintro ⟨z,hz⟩
    exact signs_tait hp h.cubic hz
  · rintro ⟨a,ha⟩
    exact tait_signs h ha

/-- The remaining finite statement. This is a proposition, not a proof. -/
def SignGoal : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] (H : Hypermap E),
    H.PlanarBridgeless → H.PlainCubic → ∃ z, Signs H z

def HypermapGoal : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] (H : Hypermap E),
    H.PlanarBridgeless → H.FourColorable

theorem finite_iff : SignGoal ↔ HypermapGoal := by
  constructor
  · intro signs E _ _ H h
    have h1 : H.cube.PlanarBridgeless :=
      ⟨H.planar_cube.mpr h.planar,H.bridgeless_cube.mpr h.bridgeless⟩
    have h2 : H.cube.PlainCubic := ⟨H.plain_cube,H.cubic_cube⟩
    exact H.cube_colorable ((signs_iff h1.planar h2).mp (signs H.cube h1 h2))
  · intro col E _ _ H h h2
    exact (signs_iff h.planar h2).mpr (col H h)

open FourColor.RealPlane

/-- The unproved input is displayed, also in the final theorem type. -/
theorem real_plane_of_signs (solution : SignGoal) :
    ∀ m : Map, SimpleMap m → ColorableWith 4 m := by
  apply compactness_extension
  intro m hm
  obtain ⟨E,i,j,H,h,back⟩ := discretize_to_hypermap hm
  exact back ((finite_iff.mp solution) H h)

end Xinghan.Plane
