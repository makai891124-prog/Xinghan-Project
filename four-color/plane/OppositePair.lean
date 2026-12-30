import ProjectionGoal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


abbrev Hue := Boundary.Color
variable {a b c d e f : Hue}

/-- Record on a hexagon using the full palette. -/
structure FullSix (a b c d e f : Hue) : Prop where
  ab : a ≠ b
  bc : b ≠ c
  cd : c ≠ d
  de : d ≠ e
  ef : e ≠ f
  fa : f ≠ a
  onto : ∀ i : Hue, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e ∨ i = f

def marked (a b c d e f : Hue) : Prop :=
  f = b ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f

lemma rotate_six (h : FullSix a b c d e f) : FullSix b c d e f a := by
  refine ⟨h.bc,h.cd,h.de,h.ef,h.fa,h.ab,?_⟩
  intro i
  have := h.onto i
  tauto

lemma reflect_six (h : FullSix a b c d e f) : FullSix b a f e d c := by
  refine ⟨h.ab.symm,h.fa.symm,h.ef.symm,h.de.symm,h.cd.symm,h.bc.symm,?_⟩
  intro i
  have := h.onto i
  tauto

lemma reflect_mark : marked a b c d e f ↔ marked a f e d c b := by
  unfold marked
  rw [eq_comm (a:=f)]
  tauto

lemma no_twin_marks (j : marked a b c d e f) (k : marked b c d e f a) : False :=
  j.2.2.1 k.1

/-- A singly occurring centre colour looking at two equal flanks.
    If c=e, the remaining fourth colour has to be at d. Otherwise
    a,b,c,e already exhaust the palette and d has to be b. -/
theorem transfer_mark (h : FullSix a b c d e f) (j : marked a b c d e f) :
    marked d e f a b c ∨ marked e f a b c d := by
  obtain ⟨rfl,u,v,w,r,z⟩ := j
  by_cases t : c = e
  · have k : d ≠ f := by
      intro l
      obtain ⟨i,i1,i2,i3⟩ := Kempe.three_miss a f e
      have m := h.onto i
      rw [t,l] at m
      tauto
    exact Or.inl ⟨t,h.de,k,w.symm,k,h.cd.symm⟩
  · have all : Kempe.Distinct id a f c e := ⟨u,v,r,h.bc,h.ef.symm,t⟩
    have k : d = f := by
      rcases all.covers d with t|t|t|t
      · exact False.elim (w t.symm)
      · exact t
      · exact False.elim (h.cd t.symm)
      · exact False.elim (h.de t)
    exact Or.inr ⟨k,h.ef,r.symm,h.ef,Ne.symm t,h.de.symm⟩

lemma transfer_pair (h : FullSix a b c d e f) :
    marked a b c d e f ∨ marked b c d e f a →
    marked d e f a b c ∨ marked e f a b c d := by
  rintro (j|j)
  · exact transfer_mark h j
  · rcases transfer_mark (reflect_six h) (reflect_mark.mp j) with l|l
    · exact Or.inr (reflect_mark.mpr l)
    · exact Or.inl (reflect_mark.mpr l)

lemma tally_disjoint {P Q : Prop} (ex : P → Q → False) :
    tally P + tally Q = tally (P ∨ Q) := by
  by_cases h : P
  · rw [tally_yes h,tally_no (ex h),tally_yes (Or.inl h : P ∨ Q)]
  · simp [tally,h]

theorem opposite_pair (h : FullSix a b c d e f) :
    tally (marked a b c d e f) + tally (marked b c d e f a) =
    tally (marked d e f a b c) + tally (marked e f a b c d) := by
  rw [tally_disjoint no_twin_marks,tally_disjoint no_twin_marks]
  exact congrArg tally (propext ⟨transfer_pair h,
    transfer_pair (rotate_six (rotate_six (rotate_six h)))⟩)

end Xinghan.Plane
