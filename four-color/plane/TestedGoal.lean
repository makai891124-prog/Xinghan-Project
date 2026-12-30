import DiscardTests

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
variable [Fintype V]

/-- The enlarged graph can be nonplanar. -/
def TestedWitness (R : V → V → Prop) (h : Neighbours R) :=
  ∃ x i a b K E H, Shared (asGraph h) x i a b ∧ a ≠ b ∧
    OnePair R x i K ∧ Remnant R K E ∧ ExtraTests E H a b ∧ dry K H ∧ spanSum K b H ≠ 0

def TestedGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V),
    ∀ h : Restricted R S, TestedWitness R h.simple

theorem tested_of_spanning (solution : SpanningGoal) : TestedGoal := by
  intro V _ R S h
  obtain ⟨x,i,a,b,K,E,k,ne,p,e,t⟩ := solution R S h
  exact ⟨x,i,a,b,K,E,E,k,ne,p,e,⟨Finset.Subset.refl _,fun _ m => .inl m⟩,e.outside,t⟩

theorem colour_from_tests (h : Restricted R S) (w : TestedWitness R h.simple) :
    Boundary.Colorable R := by
  obtain ⟨x,i,a,b,K,E,H,k,ne,p,e,u,d,t⟩ := w
  have m : R x i := k.xi
  have z : AroundEdge R S x i := by
    refine ⟨h.simple,h.drawn,h.names,?_⟩
    intro j hj
    have names := h.names x i m
    apply h.cuts (K:={x,i,j}) (t:=j)
    · intro l hl
      simp only [Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl|rfl|rfl
      · exact names.1
      · exact names.2
      · exact hj
    · intro l hl r hr ne
      simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] at hl hr
      rcases hl.2 with rfl | rfl | h'
      · rcases hr.2 with rfl | rfl | h'
        · exact (ne rfl).elim
        · exact m
        · exact (hr.1 h').elim
      · rcases hr.2 with rfl | rfl | h'
        · exact h.simple.back _ _ m
        · exact (ne rfl).elim
        · exact (hr.1 h').elim
      · exact (hl.1 h').elim
  obtain ⟨f,_,_,q⟩ := repair_with_tests z k ne p e u d t
  exact ⟨patchEdge R x i f,q⟩

theorem signs_of_tests (solution : TestedGoal) : SignGoal := by
  intro D _ _ G hp h
  apply (signs_iff hp.planar h).mpr
  by_contra bad
  let _ : Fintype (Lands G) := Fintype.ofFinite _
  obtain ⟨R,S,z⟩ := names_failure hp h.plain bad
  have g := first_restrictions z
  exact (critical_graph z).bad (colour_from_tests g (solution R S g))

theorem real_plane_of_tests (solution : TestedGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (signs_of_tests solution)

end Xinghan.Plane
