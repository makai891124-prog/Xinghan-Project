import RecedePressure
import ForceBands

namespace Xinghan.Recede
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force
open scoped Classical
variable {S T : ℕ → Prop} {x y u v r s t p q m n k h B H : ℕ}

variable {F U V E : Finset ℕ} {l : ℕ}

def receipt (r x y : ℕ) : Finset ℕ := {r,y,r+x,r-x,r+y,r-y}

theorem receipt_size : (receipt r x y).card ≤ 6 := by
  unfold receipt
  repeat' refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

theorem untouched (a : r ∉ spoiled x F) (b : y ∉ spoiled r F) (i : x ≤ r) (j0 : y ≤ r) :
    Disjoint (receipt r x y) F := by
  apply disjoint_left.mpr
  intro z k d
  have p : r ∉ F := unhit a
  have q : y ∉ F := unhit b
  have u (t : ℕ) (v : t ∉ spoiled x F) : t ≠ z-x ∧ t ≠ z+x := by
    constructor
    · intro i;apply v;unfold spoiled
      exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨_,d,i.symm⟩)))
    intro i;apply v;unfold spoiled
    exact mem_union_right _ (mem_image.mpr ⟨_,d,by omega⟩)
  have w : y ≠ z-r ∧ y ≠ r-z := by
    constructor
    · intro i;apply b;unfold spoiled
      exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨_,d,i.symm⟩)))
    intro i;apply b;unfold spoiled
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,d,i.symm⟩))
  have j := u r a
  have n : z ≠ r := by rintro rfl; contradiction
  have m : z ≠ y := by rintro rfl; contradiction
  simp only [receipt,mem_insert,mem_singleton] at k
  omega

theorem pick (h : 4*F.card < U.card) (x : ℕ) :
    ∃ t ∈ U, t ∉ spoiled x F := by
  by_contra! v
  exact h.not_ge (le_trans (card_le_card (show U ⊆ spoiled x F from
    fun i k => v _ k)) (damage _ _))

def cert (x B H : ℕ) (U : Finset ℕ) : Prop :=
  ∃ r ∈ parents x B, ∃ y ∈ arms r x H, U = receipt r x y

theorem cert.ne (c : cert x B H U) : U.Nonempty := by
  obtain ⟨r,_,y,_,rfl⟩ := c
  exact ⟨r,by simp [receipt]⟩

theorem cert.small (c : cert x B H U) : U.card ≤ 6 := by
  obtain ⟨r,_,y,_,rfl⟩ := c
  exact receipt_size

def Bundle (x B H k : ℕ) := ∃ W : Finset (Finset ℕ),
  W.card=k ∧ (∀ U ∈ W, cert x B H U) ∧ ∀ U ∈ W, ∀ V ∈ W, U≠V → Disjoint U V

theorem assemble (a : 24*k ≤ U.card) (b : U ⊆ parents x B)
    (g : ∀ r ∈ U, 24*k ≤ (arms r x H).card) (l : n ≤ k) : Bundle x B H n := by
  induction n with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    obtain ⟨W,c,t,d⟩ := ih (by omega)
    let R := W.biUnion id
    have cap : R.card ≤ 6*n := by
      refine card_biUnion_le.trans ?_
      have z := sum_le_sum (s:=W) (fun S a => (t S a).small)
      rw [sum_const,smul_eq_mul,c] at z
      exact le_trans z (by omega)
    obtain ⟨r,j,o⟩ := pick (F:=R) (U:=U) (by omega) x
    have e := g r j
    obtain ⟨y,w,h⟩ := pick (F:=R) (U:=arms r x H) (by omega) r
    have z := untouched o h (mem_filter.mp (b j)).2.lt.le (mem_filter.mp w).2.1.2.1.lt.le
    let S := receipt r x y
    have f : cert x B H S := ⟨r,b j,y,w,rfl⟩
    have p (T) (u : T ∈ W) : Disjoint S T :=
      z.mono_right (fun i a => mem_biUnion.mpr ⟨T,u,a⟩)
    have v : S ∉ W := by
      intro k
      obtain ⟨i,q⟩ := f.ne
      exact disjoint_left.mp (p _ k) q q
    refine ⟨insert S W,by rw [card_insert_of_notMem v,c],?_,?_⟩
    · intro T u
      rcases mem_insert.mp u with e|e
      · exact e.symm ▸ f
      exact t _ e
    intro T u V v z
    rcases mem_insert.mp u with e|e <;> rcases mem_insert.mp v with q|q
    · exact (z (e.trans q.symm)).elim
    · subst T; exact p _ q
    · subst V; exact (p _ e).symm
    exact d _ e _ q z

theorem pressure (a : Region S) (v : Before S H) (i : S x)
    (n : E.card + 24*k ≤ (parents x B).card)
    (g : ∀ r ∈ parents x B, r ∉ E → 24*k+(dark H).card ≤ (grounds r H).card) :
    Bundle x B H k := by
  have t := a.density v i g
  exact assemble (k:=k) (U:=((parents x B).filter (fun r => 24*k ≤ (arms r x H).card))) (by omega) (filter_subset _ _) (fun _ z => (mem_filter.mp z).2) le_rfl

end Xinghan.Recede
