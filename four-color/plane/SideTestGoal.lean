import ExteriorCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

variable {c d e h l : V} {f : V → Hue}

def SideTestGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V), Restricted R S →
    12 ≤ (S.filter (testingAt R S)).card →
    ∃ x i a b c d e h l, LightAt R S x i ∧ TwinSides R x i a b c d e h l ∧
      0 < threeSignals R x i a b c d e h l

theorem signs_of_side_tests (proof : SideTestGoal) : SignGoal := by
  intro D _ _ G hp h
  apply (signs_iff hp.planar h).mpr
  by_contra bad
  let _ : Fintype (Lands G) := Fintype.ofFinite _
  obtain ⟨R,S,z⟩ := names_failure hp h.plain bad
  obtain ⟨_,_,_,_,_,_,_,_,_,_,k,p⟩ := proof R S (first_restrictions z) (many_tests z)
  exact (critical_graph z).bad (fill_three z.simple z.names k p)

theorem real_plane_of_side_tests (proof : SideTestGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (signs_of_side_tests proof)

end Xinghan.Plane
