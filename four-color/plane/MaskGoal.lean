import MorePositions

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}
open Fin.CommRing
variable {E H : Finset (V × V)}
variable {T : Tables V} {Z : V → Prop} {M : V → Prop}
def MaskWitness [Fintype V] (R : V → V → Prop) (h : Neighbours R) (Z : V → V → V → Prop) :=
  ∃ x i a b E M, Shared (asGraph h) x i a b ∧ a ≠ b ∧
    GapList R x i E ∧ thirdCoeff E x i a b (Z x i) M ≠ 0

def MaskGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V),
    ∀ h : Restricted R S, MaskWitness R h.simple (thirdZone R)

def AllPartsGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V),
    ∀ h : Restricted R S, MaskWitness R h.simple (fun _ _ _ => True)

theorem full_of_masks (solution : MaskGoal) : AllPartsGoal := by
  intro V _ R S h
  obtain ⟨x,i,a,b,E,M,k,ne,g,t⟩ := solution R S h
  obtain ⟨L,u⟩ := mask_lift (V:=V) (Z':=fun _ => True) (fun _ _ => trivial) t
  exact ⟨x,i,a,b,E,L,k,ne,g,u⟩

theorem detects_colour [Fintype V] (z : CriticalNet R S)
    {Z : V → V → V → Prop} (w : MaskWitness R z.simple Z) : False := by
  obtain ⟨x,i,a,b,E,M,k,ne,g,t⟩ := w
  obtain ⟨f,_,_,_,q⟩ := repair_from_coefficient (around_critical z k.xi) k ne g t
  exact (critical_graph z).bad ⟨patchEdge R x i f,q⟩

theorem signs_of_parts (solution : AllPartsGoal) : SignGoal := by
  intro D _ _ G hp h
  apply (signs_iff hp.planar h).mpr
  by_contra bad
  let _ : Fintype (Lands G) := Fintype.ofFinite _
  obtain ⟨R,S,z⟩ := names_failure hp h.plain bad
  exact detects_colour z (solution R S (first_restrictions z))

theorem real_plane_of_parts (solution : AllPartsGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (signs_of_parts solution)

theorem real_plane_of_masks (solution : MaskGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_parts (full_of_masks solution)

end Xinghan.Plane
