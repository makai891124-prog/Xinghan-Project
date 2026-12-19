import RecedeGate

namespace Xinghan.Recede
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force
open scoped Classical
variable {S T : ℕ → Prop} {x y u v r s t p q m n k h B H : ℕ}

variable {U V E : Finset ℕ}

noncomputable def ballots (r H : ℕ) :=
  (range H).filter (fun y => Fall r y ∧ Ground y)

noncomputable def arms (r x H : ℕ) :=
  (range H).filter (fun y => clash r x y ∧ Ground y)

noncomputable def grounds (r H : ℕ) :=
  (range H).filter (fun y => Fall r y)

noncomputable def dark (H : ℕ) :=
  (range H).filter (fun y => ¬Ground y)

noncomputable def parents (x B : ℕ) :=
  (range (B+1)).filter (fun r => Fall r x)

theorem cost (r H : ℕ) :
    (grounds r H).card ≤ (ballots r H).card + (dark H).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro y k
  obtain ⟨t,g⟩ := mem_filter.mp k
  by_cases b : Ground y
  · exact mem_union_left _ (mem_filter.mpr ⟨t,g,b⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨t,b⟩)

theorem paid (v : 0 < k) (w : k ≤ (arms r x H).card) : ¬JoinAt r := by
  obtain ⟨y,i⟩ := card_pos.mp (v.trans_le w)
  obtain ⟨_,⟨a,b,f⟩,_⟩ := mem_filter.mp i
  exact fun j => f (j _ _ a b)

namespace Region
variable (a : Region S)
include a

theorem collects (b : Before S H) (i : S x) (e : Fall r x) :
    ballots r H = arms r x H := by
  ext y
  constructor
  · intro h
    obtain ⟨t,j,g⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨t,a.conflict b i e j (fun z => a.outside _ z g)
      (mem_range.mp t),g⟩
  intro h
  obtain ⟨w,⟨_,p,_⟩,v⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨w,p,v⟩

theorem capacity (b : Before S H) (i : S x) (e : Fall r x)
    (w : k+(dark H).card ≤ (grounds r H).card) : k ≤ (arms r x H).card := by
  rw [←a.collects b i e]
  exact Nat.le_of_add_le_add_right (w.trans (cost r H))

theorem density (b : Before S H) (i : S x)
    (l : ∀ r ∈ parents x B, r ∉ E → k+(dark H).card ≤ (grounds r H).card) :
    (parents x B).card ≤ E.card +
      ((parents x B).filter (fun r => k ≤ (arms r x H).card)).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro r j
  by_cases t : r ∈ E
  · exact mem_union_left _ t
  exact mem_union_right _ (mem_filter.mpr ⟨j,a.capacity b i (mem_filter.mp j).2 (l r j t)⟩)

theorem shortage (b : Before S H) (i : S x)
    (l : ∀ r ∈ parents x B, r ∉ E → (dark H).card < (grounds r H).card)
    (j : ∀ r ∈ parents x B, JoinAt r) : (parents x B).card ≤ E.card := by
  refine card_le_card ?_
  intro r v
  by_contra d
  have q := l r v d
  exact paid (k:=1) (by omega) (a.capacity b i (mem_filter.mp v).2 (by omega)) (j r v)

theorem misses (b : Before S H) (i : S x) :
    ∀ r ∈ parents x B, r < H → S r := by
  intro r v l
  exact a.upper _ _ (mem_filter.mp v).2 i
    (fun g => b r l ⟨g,x,(mem_filter.mp v).2,i⟩)

theorem headroom (b : Before S H) (i : S x) (h : B < H) :
    parents x B ⊆ dark H := by
  intro r v
  have t := (mem_filter.mp v).1
  have l : r < H := by rw [mem_range] at t;omega
  exact mem_filter.mpr ⟨mem_range.mpr l,a.outside _ (a.misses b i r v l)⟩

end Region
end Xinghan.Recede
