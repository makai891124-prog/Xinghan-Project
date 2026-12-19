import RecedeBundle
import RecedeSink

namespace Xinghan.Recede
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force
open scoped Classical
variable {S T : ℕ → Prop} {x y u v r s t p q m n k h B H : ℕ}

variable {P : ℕ → Prop} {E : Finset ℕ}

/-- A regular ancestor of a genuine failure gate. -/
def Stamp (P S : ℕ → Prop) (x : ℕ) :=
  P x ∧ ∃ t, Defect S t ∧ Drain x t

def Pending (P S : ℕ → Prop) (H : ℕ) :=
  ∀ x < H, ¬Stamp P S x

noncomputable def shadow (P : ℕ → Prop) (H : ℕ) :=
  (range H).filter (fun y => ¬(Ground y ∧ P y))

theorem behind (a : Before S H) : Pending P S H := by
  rintro x l ⟨_,t,⟨w,_⟩,d⟩
  exact a t (lt_of_le_of_lt (drains_le d) l) w

theorem front (a : Region S) (i : S x) (j : CanJoin x y) (g : Ground y) (p : P y) :
    Stamp P S y := by
  obtain ⟨t,d,k⟩ := a.sink g (a.joins_hit i j)
  exact ⟨p,t,k,d⟩

theorem radius (a : Region S) (i : S x) (v : Pending P S H) (e : Fall r x) :
    (grounds r H).card ≤ (shadow P H).card + (arms r x H).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro y u
  obtain ⟨t,f⟩ := mem_filter.mp u
  by_cases b : Ground y ∧ P y
  · exact mem_union_right _ (mem_filter.mpr ⟨t,⟨e,f,fun j =>
      v y (mem_range.mp t) (front a i j b.1 b.2)⟩,b.1⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨t,b⟩)

theorem wave (a : Region S) (v : Pending P S H) (i : S x)
    (n : E.card + 24*k ≤ (parents x B).card)
    (g : ∀ r ∈ parents x B, r ∉ E →
        24*k+(shadow P H).card ≤ (grounds r H).card) :
    Bundle x B H k := by
  have j : (parents x B).card ≤ E.card + (parents x B \ E).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro r d
    by_cases b : r ∈ E
    · exact mem_union_left _ b
    exact mem_union_right _ (mem_sdiff.mpr ⟨d,b⟩)
  refine assemble (k:=k) (U:=parents x B \ E) (by omega) sdiff_subset ?_ le_rfl
  intro r d
  obtain ⟨z,b⟩ := mem_sdiff.mp d
  have l := g _ z b
  have o := radius a i v (mem_filter.mp z).2
  omega

theorem early_if_thin (a : Region S) (i : S x)
    (n : E.card + 24*k ≤ (parents x B).card)
    (g : ∀ r ∈ parents x B, r ∉ E →
        24*k+(shadow P H).card ≤ (grounds r H).card) (w : ¬Bundle x B H k) :
    ∃ y < H, Stamp P S y := by
  by_contra! b
  exact w (wave a b i n g)

theorem stamp_seen {A : Spread} {f : ℕ → ℕ} (a : Region S) (c : Coherent f) (g : A.Regular f) :
    (∃ x, S x ∧ Seen f x) ↔ ∃ y, Stamp A.P S y := by
  rw [a.sees_defect c]
  constructor
  · rintro ⟨t,d,v⟩
    obtain ⟨y,p,j⟩ := (A.recorded_iff g).mpr v
    exact ⟨y,p,t,d,j⟩
  rintro ⟨y,p,t,d,j⟩
  exact ⟨t,d,(A.recorded_iff g).mp ⟨y,p,j⟩⟩

end Xinghan.Recede
