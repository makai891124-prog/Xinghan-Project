import ComplementPair

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Shadow (Seat Ink)
open Shadow.Seat
variable {S : Finset V} {x : V}
open Shadow (Word atSeat)
variable {w : Word} {A : Reduction.Graph V} {y : Seat → V} {f : V → Boundary.Color}

variable {E : V → V → Prop}

lemma entry_tone (h : CleanRim (f ∘ y)) (m : PairedView (f ∘ y)) :
    f (y p) ≠ f (y t) ∧ f (y q) ≠ f (y p) ∧ f (y q) ≠ f (y t) ∧
    f (y s) ≠ f (y p) ∧ f (y s) ≠ f (y t) :=
  ⟨(h t).symm,(h p).symm,m.1,m.2.1,h s⟩

lemma exchange_retains (E : V → V → Prop)
    (h : CleanRim (f ∘ y)) (m : PairedView (f ∘ y)) :
    PairedView (exchangePair E y f ∘ y) := by
  obtain ⟨ne,a,b,c,d⟩ := entry_tone h m
  have fixed (i : V) (q : f i = f (y p) ∨ f i = f (y t)) :=
    exchange_fixed (y:=y) E q
  have stays (i : V) (l : f i ≠ f (y p)) (r : f i ≠ f (y t)) :
      exchangePair E y f i ≠ f (y p) ∧ exchangePair E y f i ≠ f (y t) := by
    apply (mate_cover ne _).mp
    exact (Kempe.two_paint_iff _ _ _ _ _).mpr ((mate_cover ne (f i)).mpr ⟨l,r⟩)
  simp only [PairedView,comp_apply,fixed _ (Or.inl rfl),fixed _ (Or.inr rfl),
    fixed (y r) m.2.2]
  exact ⟨(stays _ a b).2,(stays _ c d).1,m.2.2⟩

lemma exchange_other (h : CleanRim (f ∘ y)) (m : PairedView (f ∘ y))
    (miss : ¬acrossPair E y f) :
    exchangePair E y f (y q) = exchangePair E y f (y s) ↔ f (y q) ≠ f (y s) := by
  obtain ⟨ne,a,b,c,d⟩ := entry_tone h m
  have self : Kempe.Link E f (mateOne (f (y p)) (f (y t))) (mateTwo (f (y p)) (f (y t)))
      (y q) (y q) := .start ((mate_cover ne _).mpr ⟨a,b⟩)
  unfold exchangePair Kempe.switchAt
  unfold acrossPair at miss
  rw [Kempe.paint_in self,Kempe.paint_out miss]
  exact flip_complement ne a b c d

lemma switched_good (h : Fixed.Good A x f) (y : Seat → V) :
    Fixed.Good A x (exchangePair (Reduction.cut A x).edge y f) := by
  have e : Kempe.Proper (Reduction.cut A x).edge f := fun {_ _} hi => h _ _ hi
  exact fun _ _ r => Kempe.switchAt_proper e _ _ _ r

theorem paired_switch (k : Fixed.Wheel A x y) (h : Fixed.Good A x f)
    (m : PairedView (f ∘ y)) (miss : ¬ acrossPair (Reduction.cut A x).edge y f) :
    Vacancy (exchangePair (Reduction.cut A x).edge y f ∘ y) ↔ ¬Vacancy (f ∘ y) := by
  have u := wheel_clean k h
  have v := wheel_clean k (switched_good h y)
  rw [paired_exit v (exchange_retains _ u m),paired_exit u m]
  exact exchange_other u m miss

end Xinghan.Plane
