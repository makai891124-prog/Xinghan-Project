import SeamGraph

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary


variable {n m k : ℕ}

namespace Side

def post (s : Side n m) (i : Fin n) := (s.incidence.symm (.inl i)).1

def leaf (s : Side n m) (A : Finset (Fin n)) (i : Fin n) :=
  ∀ j ∈ A, s.post j = s.post i → j = i

/-- All edges except B constitute a forest on two disjoint vertex sets.
    This leaf condition includes parallel edges and isolated vertices. -/
def breaks (s : Side n m) (t : Side n k) (B : Finset (Fin n)) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → Disjoint A B →
    ∃ i ∈ A, s.leaf A i ∨ t.leaf A i

/-- At least one internal slot occurs at the same vertex. -/
def anchored (s : Side n m) (i : Fin n) : Prop :=
  ∃ j e b, s.incidence (s.post i,j) = .inr (e,b)

lemma slot_port (s : Side n m) (i : Fin n) (j : D)
    (h : s.incidence (s.post i,j) = .inl i) (x : Word n) (y : Word m) :
    s.atSlot x y (s.post i) j = x i := by simp [atSlot,h]

lemma post_slot (s : Side n m) (i : Fin n) :
    ∃ j, s.incidence (s.post i,j) = .inl i :=
  ⟨(s.incidence.symm (.inl i)).2,s.incidence.apply_symm_apply _⟩

lemma fixed_ban {s : Side n m} {i : Fin n} (h : s.anchored i) (y : Word m) :
    ∃ a, ∀ x, s.Proper x y → x i ≠ a := by
  obtain ⟨j,e,b,hj⟩ := h
  obtain ⟨q,hq⟩ := s.post_slot i
  refine ⟨y e,fun x hx he => ?_⟩
  have hqj : q = j := hx (s.post i) (by simp [atSlot,hq,hj,he])
  rw [hqj,hj] at hq
  contradiction

lemma force_port {s : Side n m} {i : Fin n} {x u : Word n} {y : Word m}
    (hx : s.Proper x y) (hu : s.Proper u y)
    (hl : s.leaf (Finset.univ.filter fun j => u j ≠ x j) i) : u i = x i := by
  obtain ⟨q,hq⟩ := s.post_slot i
  obtain ⟨j,hj⟩ := Finite.injective_iff_surjective.mp (hu (s.post i)) (x i)
  by_cases he : j = q
  · rw [he,s.slot_port _ _ hq] at hj
    exact hj
  have agree : s.atSlot x y (s.post i) j = s.atSlot u y (s.post i) j := by
    unfold atSlot
    cases h : s.incidence (s.post i,j) with
    | inr => rfl
    | inl l =>
      suffices u l = x l by simp [this]
      by_contra hne
      have hp : s.post l = s.post i := by
        unfold post
        rw [← h,s.incidence.symm_apply_apply]
        rfl
      have eq := hl l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩) hp
      rw [eq] at h
      exact he (congrArg Prod.snd (s.incidence.injective (h.trans hq.symm)))
  exact (he (hx (s.post i) (agree.trans (hj.trans (s.slot_port _ _ hq x y).symm)))).elim

lemma forest_forces {s : Side n m} {t : Side n k} {B : Finset (Fin n)}
    (h : s.breaks t B) {x u : Word n} {y : Word m} {z : Word k}
    (hx : s.Proper x y ∧ t.Proper x z) (hu : s.Proper u y ∧ t.Proper u z)
    (agree : ∀ i ∈ B, u i = x i) : u = x := by
  by_contra hn
  let A := Finset.univ.filter fun j => u j ≠ x j
  have ne : A.Nonempty := by
    by_contra e
    exact hn (funext fun i => by
      by_contra h'
      exact e ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩⟩)
  have hd : Disjoint A B := Finset.disjoint_left.mpr (fun i hi hb =>
    (Finset.mem_filter.mp hi).2 (agree i hb))
  obtain ⟨i,hi,hl⟩ := h A ne hd
  apply (Finset.mem_filter.mp hi).2
  exact hl.elim (force_port hx.1 hu.1) (force_port hx.2 hu.2)

end Side
end Xinghan.Boundary
