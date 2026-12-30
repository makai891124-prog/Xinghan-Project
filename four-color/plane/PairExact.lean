import TwoRecords

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {A : Type} {f g p : V → A} {x : V} {t : A} {S : Finset V}

theorem mix_iff (hr : Neighbours R) (hf : ProperOn (omitAt R x) f)
    (hg : ProperOn (omitAt R x) g) (hu : UsesBoth x f g p) :
    ProperOn (omitAt R x) p ↔
    ∀ i j, Push R x f g i j → p i = g i → p j = g j := by
  constructor
  · intro hp i j e h
    exact (hu j e.1.2.1).resolve_left (fun d => hp i j e.1 (h.trans (e.2.trans d.symm)))
  · intro go i j e eq
    rcases hu i e.1 with h|h <;> rcases hu j e.2.1 with k|k
    · exact hf i j e (h.symm.trans (eq.trans k))
    · have q := go j i ⟨⟨e.2.1,e.1,hr.back _ _ e.2.2⟩,k.symm.trans (eq.symm.trans h)⟩ k
      exact hg i j e (q.symm.trans (eq.trans k))
    · have q := go i j ⟨e,h.symm.trans (eq.trans k)⟩ h
      exact hg i j e (h.symm.trans (eq.trans q))
    · exact hg i j e (h.symm.trans (eq.trans k))

theorem pair_exact (hr : Neighbours R) (hs : CoversNames R S)
    (hf : ProperOn (omitAt R x) f) (hg : ProperOn (omitAt R x) g) (t : A) :
    ¬ ThreadAt R x f g t ↔ ∃ p, ProperOn R p ∧ p x = t ∧ UsesBoth x f g p := by
  constructor
  · intro no
    have absent : t ∉ (friends R S x).image (composeAt R x f g t) := by
      intro q
      obtain ⟨i,hi,r⟩ := Finset.mem_image.mp q
      exact mix_absent no (friend_mem.mp hi).2 r
    refine ⟨_,restore_vertex hr hs (mix_valid hr hf hg t) absent,?_,?_⟩
    · simp only [resetAt,ite_true]
    · intro i ne
      rw [resetAt,ite_eq_right ne]
      unfold composeAt
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
  · rintro ⟨p,hp,hx,hu⟩
    exact mix_forced hr hp hu hx

theorem all_threads (z : CriticalNet R S) {f g : V → Quad}
    (hf : ProperOn (omitAt R x) f) (hg : ProperOn (omitAt R x) g) (t : Quad) :
    ThreadAt R x f g t := by
  by_contra no
  obtain ⟨p,hp,_⟩ := (pair_exact z.simple z.names hf hg t).mp no
  exact z.failure ⟨p,hp⟩

end Xinghan.Plane
