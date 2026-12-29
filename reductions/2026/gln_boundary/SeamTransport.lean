import SeamPush
import SeamOrbit

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary


variable {n m k : ℕ} {K : Type} [Field K]

namespace Side

lemma potential {s : Side n m} {t : Side n k} {B : Finset (Fin n)} (h : s.breaks t B)
    (d : Word n) (A : Finset (Fin n)) (ha : Disjoint A B) :
    ∃ r : Fin s.vertices → D, ∃ u : Fin t.vertices → D,
      ∀ j ∈ A, d j + r (s.post j) + u (t.post j) = 0 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : A.Nonempty
    · obtain ⟨i,hi,hl⟩ := h A he ha
      obtain ⟨r,u,hu⟩ := ih (A.erase i) (Finset.erase_ssubset hi)
        (Disjoint.mono_left (Finset.erase_subset _ _) ha)
      rcases hl with hs|ht
      · refine ⟨Function.update r (s.post i) (-(d i + u (t.post i))),u,?_⟩
        intro j hj
        by_cases eq : j = i
        · subst j; rw [Function.update_self]; abel
        · rw [Function.update_of_ne (mt (hs j hj) eq)]
          exact hu j (Finset.mem_erase.mpr ⟨eq,hj⟩)
      · refine ⟨r,Function.update u (t.post i) (-(d i + r (s.post i))),?_⟩
        intro j hj
        by_cases eq : j = i
        · subst j; rw [Function.update_self]; abel
        · rw [Function.update_of_ne (mt (ht j hj) eq)]
          exact hu j (Finset.mem_erase.mpr ⟨eq,hj⟩)
    · exact ⟨0,0,fun i hi => (he ⟨i,hi⟩).elim⟩

def separated (s : Side n m) := Function.Injective s.post

lemma forest_left {s : Side n m} (hs : s.separated) (t : Side n k) : s.breaks t ∅ := by
  intro A ha _
  obtain ⟨i,hi⟩ := ha
  exact ⟨i,hi,Or.inl (fun _ _ he => hs he)⟩

end Side

namespace Palette
variable (p : Palette K)
open Classical

/-- The same two shifts work for every choice of internal dots. Both graphs
and all vertices stay fixed, including on zero readings. -/
theorem transport {s : Side n m} {t : Side n k} {B : Finset (Fin n)}
    (h : s.breaks t B) (d : Word n) :
    ∃ l : Word m, ∃ r : Word k, ∃ e : Word n, (∀ i, i ∉ B → e i = 0) ∧
      ∀ a b, p.reading s t (a+l) (b+r) e = p.reading s t a b d := by
  obtain ⟨l,r,hr⟩ := Side.potential h d (Finset.univ \ B) Finset.sdiff_disjoint
  exact ⟨s.insideShift l,t.insideShift r,d + s.outsideShift l + t.outsideShift r,
    fun i hi => hr i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩),
    fun a b => p.reading_shift s t a b d l r⟩

theorem transport_all {s : Side n m} {t : Side n k} (h : s.breaks t ∅) (d : Word n) :
    ∃ l : Word m, ∃ r : Word k,
      ∀ a b, p.reading s t (a+l) (b+r) 0 = p.reading s t a b d := by
  obtain ⟨l,r,e,he,ht⟩ := p.transport h d
  have eq : e = 0 := funext fun j => he j (Finset.notMem_empty _)
  exact ⟨l,r,eq ▸ ht⟩

theorem internal_rank {s : Side n m} (hs : s.separated) :
    Submodule.span K (Set.range (p.response s)) = p.orbit s := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨a,rfl⟩
    apply Submodule.subset_span
    refine ⟨(a,0),?_⟩
    funext x
    simp [mark]
  · apply Submodule.span_le.mpr
    rintro f ⟨⟨a,d⟩,rfl⟩
    apply Submodule.subset_span
    let r := Function.extend s.post d (fun _ => 0)
    let l := s.insideShift r
    have ho : s.outsideShift r = d := by
      funext i
      exact Function.Injective.extend_apply hs d (fun _ => 0) i
    refine ⟨a-l,?_⟩
    funext x
    have he := p.response_shift s (a-l) x r
    rw [ho,show a-l+s.insideShift r = a from sub_add_cancel a l] at he
    exact he.symm

end Palette
end Xinghan.Boundary
