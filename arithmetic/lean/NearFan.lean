import RecedeBundle

namespace Xinghan.Near
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force Recede Flight
open scoped Classical
variable {S P : ℕ → Prop} {x y u v r s t p q m n k h B H a b l M : ℕ}
variable {U V F T J Z : Finset ℕ}

/-- All interior labels except 3 and interior vertices are charged.
The long branch ends at M and the short branch ends at y. -/
def up (r x : ℕ) := insert x (labels r x)
def low (x M : ℕ) := insert x (labels x M)
def ticket (r M z v y : ℕ) (T : Finset ℕ) :=
  up r z ∪ low v M ∪ up r y ∪ T

structure Supply (r M k : ℕ) (U V Z : Finset ℕ) : Prop where
  first : ∀ z ∈ U, Plain r z
  last : ∀ v ∈ V, Plain v M
  other : ∀ y ∈ Z, Plain r y
  count1 : 100*k ≤ U.card
  count2 : 100*k ≤ V.card
  count3 : 100*k ≤ Z.card
  connect : ∀ A ⊆ U, ∀ B ⊆ V, k ≤ A.card → k ≤ B.card →
    ∀ F : Finset ℕ, F.card ≤ 24*k → ∃ z ∈ A, ∃ v ∈ B, ∃ n T,
    Track z v n (toll z v) T ∧ n+2 ≤ Force.span z v ∧ Disjoint T F

def FlightPair (r M : ℕ) (U V Z J : Finset ℕ) : Prop :=
   ∃ z ∈ U, ∃ v ∈ V, ∃ y ∈ Z, ∃ n T,
     Track z v n (toll z v) T ∧ n+2 ≤ Force.span z v ∧ J = ticket r M z v y T

theorem clean_up (g : Plain r x) (n : x ∉ spoiled r F) : Disjoint (up r x) F := by
  exact disjoint_insert_left.mpr ⟨unhit n,upper_clean n g⟩

theorem clean_low (g : Plain x M) (n : x ∉ spoiled M F) : Disjoint (low x M) F := by
  exact disjoint_insert_left.mpr ⟨unhit n,lower_clean n g⟩

theorem select (e : 100*k ≤ U.card) (v : F.card ≤ 24*k) (x : ℕ) :
    k ≤ (U \ spoiled x F).card := by
  have n : U.card ≤ (spoiled x F).card + (U \ spoiled x F).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro i h
    by_cases p : i ∈ spoiled x F
    · exact mem_union_left _ p
    exact mem_union_right _ (mem_sdiff.mpr ⟨h,p⟩)
  have := damage x F
  omega

theorem Supply.one (a : Supply r M k U V Z) (p : 0 < k) (f : F.card ≤ 24*k) :
    ∃ J, FlightPair r M U V Z J ∧ Disjoint J F := by
  obtain ⟨z,d,v,e,n,T,c,s,o⟩ := a.connect _ sdiff_subset _ sdiff_subset
    (select a.count1 f r) (select a.count2 f M) F f
  obtain ⟨y,t⟩ := card_pos.mp (p.trans_le (select a.count3 f r))
  obtain ⟨i,j⟩ := mem_sdiff.mp d
  obtain ⟨g,h⟩ := mem_sdiff.mp e
  obtain ⟨q,b⟩ := mem_sdiff.mp t
  refine ⟨_,⟨z,i,v,g,y,q,n,T,c,s,rfl⟩,?_⟩
  exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨clean_up (a.first _ i) j,clean_low (a.last _ g) h⟩,clean_up (a.other _ q) b⟩,o⟩

theorem FlightPair.ne (w : FlightPair r M U V Z J) : J.Nonempty := by
  obtain ⟨z,_,v,_,y,_,_,_,_,_,rfl⟩ := w
  exact ⟨z,by simp [ticket,up]⟩

theorem FlightPair.size (w : FlightPair r M U V Z J) : J.card ≤ 24 := by
  obtain ⟨z,_,v,_,y,_,n,T,g,j,rfl⟩ := w
  have d := g.size
  have i : n ≤ 5 := by unfold Force.span at j;split at j <;> omega
  have h (x y : ℕ) : (up x y).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ label_size)
  have t : (low v M).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ label_size)
  unfold ticket
  refine (card_union_le _ _).trans (le_trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (h r z) t)) (h r y))) d) ?_)
  omega

end Xinghan.Near
