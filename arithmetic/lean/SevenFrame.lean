import FlatWitness
namespace Xinghan.Seven
open Finset Parity

structure Frame where
  x : ℕ
  a : ℕ
  b : ℕ
  U : Pattern
  V : Pattern

def row (d : Frame) : Fin 7 → Pattern :=
  ![{d.x,d.a,d.b},insert d.x d.U,insert d.x d.V,d.U,d.V,{d.a,d.b},{d.x}]

def sign : Fin 7 → ℤ := ![1,-1,-1,1,1,-1,1]
theorem total : ∑ i, sign i = 1 := by decide +kernel
theorem expense : ∑ i, |sign i| = 7 := by decide +kernel

def extension (N x a : ℕ) (U : Pattern) : Prop :=
  x ∉ U ∧ a ∈ U ∧ ∀ q ∈ U, q ≠ a → N < (x*q)^2

def fits (N : ℕ) (d : Frame) : Prop :=
  Function.Injective (row d) ∧ d.x ≠ d.a ∧ d.x ≠ d.b ∧ d.a ≠ d.b ∧
  N < (d.x*d.a*d.b)^2 ∧ extension N d.x d.a d.U ∧ extension N d.x d.b d.V

variable {N j x a : ℕ} {C U : Pattern} {d : Frame}

def hit (C D : Pattern) : ℤ := if C ⊆ D then 1 else 0

theorem shift (h : extension N x a U) (hc : C ∈ cheap N (activeRows N j)) :
    hit C (insert x U) - hit C U = hit C {x,a} - hit C {a} := by
  obtain ⟨hx,ha,ho⟩ := h
  have hxa : x ≠ a := fun e => hx (e.symm ▸ ha)
  unfold hit
  by_cases hm : x ∈ C
  · have h1 : ¬ C ⊆ U := fun hs => hx (hs hm)
    have h2 : ¬ C ⊆ {a} := fun hs => hxa (mem_singleton.mp (hs hm))
    have he : C ⊆ insert x U ↔ C ⊆ {x,a} := by
      refine ⟨fun hs q hq => ?_,fun hs => hs.trans (insert_subset_insert x (singleton_subset_iff.mpr ha))⟩
      by_cases hq' : q = x
      · simp [hq']
      have hqu := (mem_insert.mp (hs hq)).resolve_left hq'
      by_cases hq'' : q = a
      · simp [hq'']
      have hsub : ({x,q} : Pattern) ⊆ C := by simp [insert_subset_iff,hm,hq]
      have hk := (subsetCost hsub (fun r hr =>
        (univ_mem.mp (mem_powerset.mp (mem_filter.mp (mem_filter.mp hc).1).1 hr)).1.pos)).trans
          (mem_filter.mp hc).2
      exfalso
      apply (ho q hqu hq'').not_ge
      simpa [Ne.symm hq'] using hk
    simp [he,h1,h2]
  · have hh (D : Pattern) : C ⊆ insert x D ↔ C ⊆ D := by
      exact ⟨fun hs q hq => (mem_insert.mp (hs hq)).resolve_left
        (fun e => hm (e ▸ hq)),fun hs => hs.trans (subset_insert _ _)⟩
    simp only [hh,sub_self]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem cancel (hf : fits N d) (hc : C ∈ cheap N (activeRows N j)) :
    (∑ i, if C ⊆ row d i then sign i else 0) = 0 := by
  have hu := shift hf.2.2.2.2.2.1 hc
  have hv := shift hf.2.2.2.2.2.2 hc
  obtain ⟨_,hxa,hxb,hab,ho,_⟩ := hf
  have hn : ¬ ({d.x,d.a,d.b} : Pattern) ⊆ C := by
    intro hs
    have hk := (subsetCost hs (fun r hr =>
      (univ_mem.mp (mem_powerset.mp (mem_filter.mp (mem_filter.mp hc).1).1 hr)).1.pos)).trans
        (mem_filter.mp hc).2
    apply ho.not_ge
    simpa [hxa,hxb,hab,mul_assoc] using hk
  have hne := (mem_filter.mp (mem_filter.mp hc).1).2.1
  have base : hit C {d.x,d.a,d.b} - hit C {d.x,d.a} - hit C {d.x,d.b}
      + hit C {d.a} + hit C {d.b} - hit C {d.a,d.b} + hit C {d.x} = 0 := by
    by_cases hs : C ⊆ {d.x,d.a,d.b}
    · have her : C ∈ ({d.x,d.a,d.b} : Pattern).powerset := mem_powerset.mpr hs
      have hh : ({d.x,d.a,d.b} : Pattern).powerset =
          {∅,{d.x},{d.a},{d.b},{d.x,d.a},{d.x,d.b},{d.a,d.b},{d.x,d.a,d.b}} := by
        ext T
        simp only [powerset_insert,mem_union,mem_image,mem_singleton,mem_insert]
        aesop
      rw [hh] at her
      simp only [mem_insert,mem_singleton] at her
      rcases her with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (not_nonempty_empty hne).elim
      all_goals try exact (hn (Subset.refl _)).elim
      all_goals
        simp only [hit,insert_subset_iff,singleton_subset_iff,mem_insert,mem_singleton]
        simp [hxa,hxb,hab,Ne.symm hxa,Ne.symm hxb,Ne.symm hab]
    · unfold hit
      have h1 : ¬ C ⊆ {d.x,d.a} := fun ha => hs (ha.trans (by simp [insert_subset_iff]))
      have h2 : ¬ C ⊆ {d.x,d.b} := fun ha => hs (ha.trans (by simp [insert_subset_iff]))
      have h3 : ¬ C ⊆ {d.a,d.b} := fun ha => hs (ha.trans (by simp))
      have h4 : ¬ C ⊆ {d.a} := fun ha => hs (ha.trans (by simp))
      have h5 : ¬ C ⊆ {d.b} := fun ha => hs (ha.trans (by simp))
      have h6 : ¬ C ⊆ {d.x} := fun ha => hs (ha.trans (by simp))
      simp [hs,h1,h2,h3,h4,h5,h6]
  have rwc (i : Fin 7) : (if C ⊆ row d i then sign i else 0) = sign i * hit C (row d i) := by
    simp [hit]
  simp_rw [rwc]
  norm_num [Fin.sum_univ_succ,sign,row]
  linarith

end Xinghan.Seven
