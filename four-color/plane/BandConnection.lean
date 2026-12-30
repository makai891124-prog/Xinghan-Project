import ArcCuts

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}

def nextTo (i j : I) := i < j ∧ ∀ k, i < k → j ≤ k

lemma end_of_first (z : DiskOrder Q) (a : I) : ∃ i, Q a i ∧ ¬opens Q i := by
  let S := Finset.univ.filter (Q a)
  have h : S.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.eqv.refl _⟩⟩
  have r := (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  refine ⟨_,r,?_⟩
  rintro ⟨k,e,f⟩
  exact not_lt_of_ge (Finset.le_max' S k
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.eqv.trans r f⟩)) e

lemma next_exists (e : i < j) : ∃ k, nextTo i k := by
  let S := Finset.univ.filter (i < ·)
  have h : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  exact ⟨_,(Finset.mem_filter.mp (Finset.min'_mem _ h)).2,
    fun k t => Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩)⟩

/-- For an actual projected component relation, every consecutive pair
    with the same band belongs to a common block. -/
theorem band_connection (a : DiskOrder P) (z : DiskOrder Q) (h : Resonates P Q)
    (step : ∀ ⦃i j⦄, nextTo i j → bandSign P i = bandSign P j → Q i j)
    (first : ∀ k, i ≤ k) (last : ∀ k, k ≤ j) : Q i j := by
  obtain ⟨l,u,e⟩ := end_of_first z i
  rcases (last l).eq_or_lt with m|m
  · exact m ▸ u
  have no : ¬shuts Q i := fun ⟨k,t,_⟩ => not_lt_of_ge (first k) t
  have w := outer_whole z (z.eqv.symm u) e no
  have sep : whole Q (fun k => k ≤ l) := by
    intro s t f r
    exact (w f ⟨r,not_lt_of_ge (first s)⟩).1
  obtain ⟨k,t⟩ := next_exists m
  have b := consecutive_band P t.1 t.2 (cut_inherited a z h _ sep)
  exact False.elim (e ⟨k,t.1,step t b⟩)

end Xinghan.Plane
