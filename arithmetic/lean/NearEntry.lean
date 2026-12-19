import RecedeShared

namespace Xinghan.Near
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force Recede Flight
open scoped Classical
variable {S P : ℕ → Prop} {x y u v r s t p q m n k h B H a b l M : ℕ}
variable {U V F T J Z : Finset ℕ}

structure Entry (P S : ℕ → Prop) (M : ℕ) : Prop where
  supply : P M
  lands : Hits S M
  least : ∀ t < M, P t → ¬Hits S t

theorem chosen (v : ∃ t, P t ∧ Hits S t) : ∃ M, Entry P S M := by
  obtain ⟨p,h⟩ := Nat.find_spec v
  exact ⟨_,p,h,fun z l b d => Nat.find_min v l ⟨b,d⟩⟩

theorem visible {A : Spread} {f : ℕ → ℕ} (b : A.Regular f) :
    (∃ x, S x ∧ Seen f x) ↔ ∃ M, Entry A.P S M := by
  constructor
  · rintro ⟨x,i,g⟩
    obtain ⟨t,n,d⟩ := (A.recorded_iff b).mpr g
    exact chosen ⟨t,n,x,i,d⟩
  rintro ⟨M,q⟩
  obtain ⟨x,k,d⟩ := q.lands
  exact ⟨_,k,(A.recorded_iff b).mp ⟨M,q.supply,d⟩⟩

theorem invisible (v : ¬∃ M, Entry P S M) (h : Hits S x) : ¬P x :=
  fun p => v (chosen ⟨_,p,h⟩)

theorem Entry.pending (v : Entry P S M) : Pending P S M := by
  rintro t l ⟨p,r,⟨⟨_,x,e,i⟩,_⟩,d⟩
  exact v.least t l p ⟨x,i,descend d (.cons e (.stop _))⟩

theorem Entry.compare (a : Region S) (v : Entry P S M) :
    (S M ∧ ¬Stamp P S M) ∨ (Ground M ∧ Stamp P S M) := by
  by_cases g : Ground M
  · obtain ⟨z,d,k⟩ := a.sink g v.lands
    exact .inr ⟨g,v.supply,z,k,d⟩
  obtain ⟨x,b,d⟩ := v.lands
  have m := (a.hit_or_gate d b).resolve_right (fun h => g h.1)
  refine .inl ⟨m,?_⟩
  rintro ⟨_,t,k,p⟩
  exact g (descend p k.1.1)

noncomputable def failures (P : ℕ → Prop) (M : ℕ) :=
  (range M).filter (fun t => ¬P t)

/-- Exactly n actual descent steps (pins allowed). -/
inductive Walk : ℕ → ℕ → ℕ → Prop where
 | stop (x : ℕ) : Walk x x 0
 | step {r x y n : ℕ} : Fall r x → Walk x y n → Walk r y (n+1)

theorem Walk.toPath (g : Walk x y n) : Drain x y := by
  induction g with
  | stop => exact .stop _
  | step e _ ih => exact .cons e ih

theorem Walk.glue (g : Walk x y n) (t : Walk y u k) : Walk x u (k+n) := by
  induction g with
  | stop => exact t
  | step e _ ih => exact .step e (ih t)

theorem length_fits (d : Drain x y) (p : ∀ t < x, Drain t y → ¬P t) :
    ∃ n ≤ (failures P x).card, Walk x y n := by
  induction d with
  | stop => exact ⟨0,Nat.zero_le _,.stop _⟩
  | @cons x z y e f ih =>
    obtain ⟨n,c,t⟩ := ih (fun u v => p u (v.trans e.lt))
    have j : failures P z ⊂ failures P x := by
      constructor
      · intro i b
        obtain ⟨h,k⟩ := mem_filter.mp b
        exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h).trans e.lt),k⟩
      intro sub
      have w : z ∈ failures P x := mem_filter.mpr ⟨mem_range.mpr e.lt,p _ e.lt f⟩
      exact (lt_irrefl z) (mem_range.mp (mem_filter.mp (sub w)).1)
    exact ⟨_,Nat.succ_le_of_lt (lt_of_le_of_lt c (card_lt_card j)),.step e t⟩

theorem Entry.short (v : Entry P S M) :
    ∃ x, S x ∧ ∃ n ≤ (failures P M).card, Walk M x n := by
  obtain ⟨x,i,d⟩ := v.lands
  exact ⟨x,i,length_fits d (fun t l j p => v.least _ l p ⟨x,i,j⟩)⟩

end Xinghan.Near
