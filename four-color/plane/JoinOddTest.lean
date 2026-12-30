import JoinFirst

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}

open Fin.CommRing
variable {f g u v a₁ b₁ : D → Bit} {x y : D}

variable [Fintype D]

variable {r t w : D → Bit}


/-- A binary mask constant around each face with odd total incidence. -/
structure OddTest (G : Hypermap D) (r : D → Bit) : Prop where
  face : ∀ x, r (G.face x) = r x
  odd : (∑ x, r x) ≠ 0

def crosses (G : Hypermap D) (r : D → Bit) (x : D) := r (G.edge x) ≠ r x

lemma cancels (h : G.Plain) (a : ∀ x, r (G.edge x) = r x) :
    (∑ x, r x) = 0 := by
  let k := fun x => if x = flagAt G (side G x) then r x else 0
  have eq : ∀ x, r x = k x + k (G.edge x) := by
    intro x
    dsimp only [k]
    rw [same_side,a]
    have n := (G.plainP.mp h _ (Set.mem_univ x)).2
    rcases two_flags h (side_flag G (side G x)).symm with e|e
    · rw [e,ite_eq_left rfl,ite_eq_right n,add_zero]
    rw [e,ite_eq_left rfl,ite_eq_right n.symm,zero_add]
  have s : (∑ x, k (G.edge x)) = ∑ x, k x :=
    Fintype.sum_bijective G.edge
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨G.edgeI,rfl⟩) _ _ (fun _ => rfl)
  rw [Finset.sum_congr rfl (fun x _ => eq x),Finset.sum_add_distrib,s,double]

lemma OddTest.changes (h : G.Plain) (a : OddTest G r) : ∃ x, crosses G r x := by
  by_contra n
  exact a.odd (cancels h (fun x => by
    by_contra off
    exact n ⟨x,off⟩))

def forces (G : Hypermap D) (r : D → Bit) (x : D) :=
  crosses G r (G.node x) ∧ crosses G r (G.node (G.node x))

lemma OddTest.previous (a : OddTest G r) (x : D) :
    r (G.edge (G.node x)) = r x := by
  rw [←a.face (G.edge (G.node x)),G.nodeK]

theorem OddTest.has_gate (h : G.PlainCubic) (a : OddTest G r) :
    ∃ x, forces G r x := by
  obtain ⟨x,e⟩ := a.changes h.plain
  by_cases j : crosses G r (G.node x)
  · refine ⟨G.node (G.node x),?_⟩
    unfold forces
    rw [G.cubic_eq h.cubic]
    exact ⟨e,j⟩
  have y : r (G.node x) = r x := (not_ne_iff.mp j).symm.trans (a.previous _)
  refine ⟨G.node x,?_,by rw [G.cubic_eq h.cubic]; exact e⟩
  intro k
  rw [a.previous,y] at k
  have d := a.previous (G.node (G.node x))
  rw [G.cubic_eq h.cubic] at d
  exact e (d.trans k.symm)

end Pairing

end Xinghan.Plane
