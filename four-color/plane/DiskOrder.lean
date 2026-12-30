import FractionGoal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}

/-- Equality of boundary components, with the positions ordered along a single arc. -/
structure DiskOrder {I : Type} [LinearOrder I] (P : I → I → Prop) : Prop where
  eqv : Equivalence P
  flat : ∀ ⦃a b c d⦄, a < b → b < c → c < d → P a c → P b d → P a b

def opens (P : I → I → Prop) (i : I) : Prop := ∃ j, i < j ∧ P i j

def shuts (P : I → I → Prop) (j : I) : Prop := ∃ i, i < j ∧ P i j

/-- Consecutive visits to the same block, in increasing order. -/
structure Hop (P : I → I → Prop) (i j : I) : Prop where
  lt : i < j
  same : P i j
  gap : ∀ ⦃k⦄, i < k → k < j → ¬P i k

def Turn (P : I → I → Prop) (i j : I) :=
  Hop P i j ∨ (P i j ∧ ¬ opens P i ∧ ¬ shuts P j)

lemma hop_from (o : opens P i) : ∃ j, Hop P i j := by
  let S := Finset.univ.filter fun j => i < j ∧ P i j
  obtain ⟨j,e⟩ := o
  have h : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  obtain ⟨lt,p⟩ := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  exact ⟨_,lt,p,fun k t u v => (not_lt_of_ge (Finset.min'_le S k
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,v⟩))) u⟩

lemma hop_to (z : DiskOrder P) (o : shuts P j) : ∃ i, Hop P i j := by
  let S := Finset.univ.filter fun i => i < j ∧ P i j
  obtain ⟨i,e⟩ := o
  have h : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  obtain ⟨lt,p⟩ := (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  exact ⟨_,lt,p,fun k t u v => (not_lt_of_ge (Finset.le_max' S k
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,z.eqv.trans (z.eqv.symm v) p⟩))) t⟩

omit [Fintype I] in
lemma hop_start (e : Hop P i j) : opens P i := ⟨_,e.lt,e.same⟩

omit [Fintype I] in
lemma hop_end (e : Hop P i j) : shuts P j := ⟨_,e.lt,e.same⟩

omit [Fintype I] in
lemma no_past_eq (z : DiskOrder P) (r : P i j) (a : ¬shuts P i) (b : ¬shuts P j) : i = j := by
  rcases lt_trichotomy i j with t|t|t
  · exact False.elim (b ⟨_,t,r⟩)
  · exact t
  · exact False.elim (a ⟨_,t,z.eqv.symm r⟩)

omit [Fintype I] in
lemma no_next_eq (z : DiskOrder P) (r : P i j) (a : ¬opens P i) (b : ¬opens P j) : i = j := by
  rcases lt_trichotomy i j with t|t|t
  · exact False.elim (a ⟨_,t,r⟩)
  · exact t
  · exact False.elim (b ⟨_,t,z.eqv.symm r⟩)

lemma turn_out (z : DiskOrder P) (i : I) : ∃ j, Turn P i j := by
  by_cases h : opens P i
  · obtain ⟨j,g⟩ := hop_from h
    exact ⟨j,.inl g⟩
  let S := Finset.univ.filter (P i)
  have e : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.eqv.refl i⟩⟩
  have f := (Finset.mem_filter.mp (Finset.min'_mem _ e)).2
  refine ⟨_,.inr ⟨f,h,?_⟩⟩
  rintro ⟨k,t,m⟩
  exact not_lt_of_ge (Finset.min'_le S k (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,z.eqv.trans f (z.eqv.symm m)⟩)) t

omit [Fintype I] in
lemma turn_one (z : DiskOrder P) (e : Turn P i j) (f : Turn P i k) : j = k := by
  rcases e with e|⟨a,b,c⟩ <;> rcases f with f|⟨d,g,h⟩
  · exact le_antisymm (le_of_not_gt fun t => e.gap f.lt t f.same)
      (le_of_not_gt fun t => f.gap e.lt t e.same)
  · exact False.elim (g (hop_start e))
  · exact False.elim (b (hop_start f))
  · exact no_past_eq z (z.eqv.trans (z.eqv.symm a) d) c h

omit [Fintype I] in
lemma turn_inj (z : DiskOrder P) (e : Turn P i j) (f : Turn P k j) : i = k := by
  rcases e with e|⟨a,b,c⟩ <;> rcases f with f|⟨d,g,h⟩
  · exact le_antisymm (le_of_not_gt fun t => f.gap t e.lt
      (z.eqv.trans f.same (z.eqv.symm e.same)))
      (le_of_not_gt fun t => e.gap t f.lt (z.eqv.trans e.same (z.eqv.symm f.same)))
  · exact False.elim (h (hop_end e))
  · exact False.elim (c (hop_end f))
  · exact no_next_eq z (z.eqv.trans a (z.eqv.symm d)) b g

def visits (z : DiskOrder P) : Equiv.Perm I :=
  Equiv.ofBijective (fun i => choose (turn_out z i)) (Finite.injective_iff_bijective.mp
    (fun i j e => turn_inj z (choose_spec (turn_out z i)) (e.symm ▸ choose_spec (turn_out z j))))

lemma turn_visits (z : DiskOrder P) (i : I) : Turn P i (visits z i) :=
  choose_spec (turn_out z i)

end Xinghan.Plane
