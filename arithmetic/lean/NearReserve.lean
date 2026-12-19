import NearEntry

namespace Xinghan.Near
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force Recede Flight
open scoped Classical
variable {S P : ℕ → Prop} {x y u v r s t p q m n k h B H a b l M : ℕ}
variable {U V F T J Z : Finset ℕ}

abbrev Pair := ℕ × ℕ
variable {A W : Finset Pair} {i j : Pair}

def tip (i : Pair) : Finset ℕ := {i.2,i.1-i.2,i.1+i.2}
def stem (M r : ℕ) : Finset ℕ := {r,r-M,r+M}
def Locked (F : Finset ℕ) (W : Finset Pair) : Prop :=
  (∀ i ∈ W, Disjoint (tip i) F) ∧
  ∀ i ∈ W, ∀ j ∈ W, i ≠ j → i.1 ≠ j.1 ∧ Disjoint (tip i) (tip j)

theorem insert_lock (w : Locked F W) (m : i.1 ∉ W.image Prod.fst)
    (p : Disjoint (tip i) (F ∪ W.biUnion tip)) : Locked F (insert i W) := by
  have z (j) (b : j ∈ W) : i.1 ≠ j.1 ∧ Disjoint (tip i) (tip j) :=
    ⟨fun e => m (mem_image.mpr ⟨j,b,e.symm⟩),
     p.mono_right (fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨_,b,h⟩))⟩
  constructor
  · intro t b
    rcases mem_insert.mp b with q|q
    · subst t
      exact p.mono_right (fun _ h => mem_union_left _ h)
    exact w.1 _ q
  intro a b t d h
  rcases mem_insert.mp b with e|e <;> rcases mem_insert.mp d with q|q
  · exact (h (e.trans q.symm)).elim
  · subst a;exact z _ q
  · subst t;exact ⟨(z _ e).1.symm,(z _ e).2.symm⟩
  exact w.2 _ e _ q h

theorem choose_lock (A : Finset Pair) (F : Finset ℕ) :
    ∃ W ⊆ A, Locked F W ∧
    ∀ i ∈ A, i.1 ∉ W.image Prod.fst → ∃ z ∈ F ∪ W.biUnion tip, z ∈ tip i := by
  let L := A.powerset.filter (Locked F)
  have b : Locked F ∅ := by simp [Locked]
  have p : L.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),b⟩⟩
  obtain ⟨W,h,m⟩ := exists_max_image L card p
  obtain ⟨i,j⟩ := mem_filter.mp h
  have s := mem_powerset.mp i
  refine ⟨W,s,j,fun a u n => ?_⟩
  by_contra! q
  have t : Disjoint (tip a) (F ∪ W.biUnion tip) :=
    disjoint_left.mpr (fun _ r k => q _ k r)
  have v := m (insert a W) (mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset u s),insert_lock j n t⟩)
  have z : a ∉ W := fun g => n (mem_image.mpr ⟨_,g,rfl⟩)
  rw [card_insert_of_notMem z] at v
  omega

theorem Locked.rows (j : Locked F W) (v : ∀ i ∈ W, i.1 ∈ U) : W.card ≤ U.card := by
  refine card_le_card_of_injOn Prod.fst (fun i h => v i h) ?_
  intro i h j' b e
  by_contra! n
  exact (j.2 _ h _ b n).1 e

theorem Locked.seal (j : Locked F W) (v : ∀ i ∈ W, i.1 ∈ U)
    (s : F.card ≤ 3*U.card) : (F ∪ W.biUnion tip).card ≤ 6*U.card := by
  have d : (W.biUnion tip).card ≤ 3*W.card := by
    refine card_biUnion_le.trans ?_
    have g (a : Pair) (_ : a ∈ W) : (tip a).card ≤ 3 := by
      unfold tip
      repeat' refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    have t := sum_le_sum g
    rw [sum_const,smul_eq_mul] at t
    exact t.trans (by omega)
  have := j.rows v
  exact (card_union_le _ _).trans (by omega)

theorem contract (A : Finset Pair) (F U : Finset ℕ) {d K : ℕ}
    (s : F.card ≤ 3*U.card)
    (v : ∀ i ∈ A, i.1 ∈ U)
    (l : ∀ r ∈ U, K ≤ (A.filter (fun i => i.1=r)).card)
    (b : ∀ z, (A.filter (fun i => z ∈ tip i)).card ≤ d) :
    ∃ W ⊆ A, Locked F W ∧ (U \ W.image Prod.fst).card * K ≤ (6*U.card) * d := by
  obtain ⟨W,u,w,t⟩ := choose_lock A F
  refine ⟨W,u,w,?_⟩
  let C := U \ W.image Prod.fst
  let B := F ∪ W.biUnion tip
  have p : B.card ≤ 6*U.card := w.seal (fun i h => v _ (u h)) s
  have g : C.card * K ≤ (A.filter (fun i => i.1 ∈ C)).card := by
    have m := sum_le_sum (s:=C) (fun r a => l r (mem_sdiff.mp a).1)
    rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter A C Prod.fst] at m
    exact m
  let L := fun z => A.filter (fun i => z ∈ tip i)
  have y : A.filter (fun i => i.1 ∈ C) ⊆ B.biUnion L := by
    intro i h
    obtain ⟨e,j⟩ := mem_filter.mp h
    obtain ⟨z,m,n⟩ := t i e (mem_sdiff.mp j).2
    exact mem_biUnion.mpr ⟨z,m,mem_filter.mpr ⟨e,n⟩⟩
  have f := sum_le_sum (s:=B) (fun z _ => b z)
  rw [sum_const,smul_eq_mul] at f
  exact g.trans ((card_le_card y).trans
    (card_biUnion_le.trans (f.trans (Nat.mul_le_mul_right _ p))))

end Xinghan.Near
