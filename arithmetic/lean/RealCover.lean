import SevenCover
import UniformEnergy
namespace Xinghan.Cover
open Finset Xinghan.Uniform
open scoped Classical

noncomputable def upper (E : ℕ → ℕ → Prop) (S : Finset ℕ) :=
  (S ×ˢ S).filter fun z => z.1 < z.2 ∧ E z.1 z.2

theorem oriented (E : ℕ → ℕ → Prop) (S : Finset ℕ) (f : ℕ → ℚ)
    (hs : ∀ x y, E x y → E y x) (hi : ∀ x, ¬ E x x) :
    edgeCost E S f / 2 = ∑ z ∈ upper E S, (1 - f z.1 - f z.2)^2 := by
  let g (x y : ℕ) := if x < y ∧ E x y then (1-f x-f y)^2 else 0
  have split : edgeCost E S f = ∑ x ∈ S, ∑ y ∈ S, (g x y + g y x) := by
    simp only [edgeCost,nb,sum_filter]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : E x y
    · rcases lt_trichotomy x y with a|a|a
      · simp [g,a,h,not_lt.mpr a.le]
      · subst y; exact (hi x h).elim
      · simp [g,a,h,hs _ _ h, not_lt.mpr a.le]
        ring
    · have hh : ¬ E y x := fun t => h (hs _ _ t)
      simp [g,h,hh]
  simp only [sum_add_distrib] at split
  have swap : (∑ x ∈ S, ∑ y ∈ S, g y x) = ∑ x ∈ S, ∑ y ∈ S, g x y := sum_comm
  rw [swap] at split
  rw [split, upper,sum_filter,sum_product]
  change (_ + _) / 2 = ∑ x ∈ S, ∑ y ∈ S, g x y
  ring

theorem active_seven {N j : ℕ} (E : ℕ → ℕ → Prop) (S : Finset ℕ)
    (hs : ∀ x y, E x y → E y x) (hi : ∀ x, ¬ E x x)
    (big : ∀ x y, E x y → N < (x*y)^2)
    (a : ℕ → ℕ) (b : ℕ × ℕ → ℕ)
    (ha : ∀ x ∈ S, a x ∈ activeRows N j ∧ label N (a x) = {x})
    (hb : ∀ z ∈ upper E S, b z ∈ activeRows N j ∧ label N (b z) = {z.1,z.2})
    (w : ℕ →₀ ℚ) (hw : allowed N w) (h : energy N (activeRows N j) w < 2) :
    ∃ C ⊆ S, Covers E S C ∧ C.card ≤ 7 := by
  have ha' : Set.InjOn a S := by
    intro x hx y hy he
    have hh := congrArg (label N) he
    rw [(ha x hx).2,(ha y hy).2] at hh
    exact singleton_inj.mp hh
  have hb' : Set.InjOn b (upper E S) := by
    rintro ⟨x,y⟩ hp ⟨u,v⟩ hq he
    have hxy : x < y := (mem_filter.mp hp).2.1
    have huv : u < v := (mem_filter.mp hq).2.1
    have hh := congrArg (label N) he
    rw [(hb _ hp).2,(hb _ hq).2] at hh
    have mt (t : ℕ) := Finset.ext_iff.mp hh t
    simp only [mem_insert, mem_singleton] at mt
    have := mt x
    have := mt y
    have := mt u
    have := mt v
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  have hd : Disjoint (S.image a) ((upper E S).image b) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨z,hz,he⟩ := mem_image.mp hq
    have hn := (mem_filter.mp hz).2.1.ne
    have hh := congrArg (fun t => (label N t).card) he
    simp [(ha _ hx).2,(hb _ hz).2,hn] at hh
  have sub : S.image a ∪ (upper E S).image b ⊆ activeRows N j := by
    intro p hp
    rcases mem_union.mp hp with h' | h'
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h'
      exact (ha x hx).1
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h'
      exact (hb z hz).1
  let f := fun x => 1 + w x
  apply seven E hs hi f S
  rw [oriented E S f hs hi]
  apply lt_of_le_of_lt _ h
  have hsum : (∑ p ∈ S.image a ∪ (upper E S).image b, (residual N w p)^2)
      ≤ energy N (activeRows N j) w :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
  rw [sum_union hd,sum_image ha',sum_image hb'] at hsum
  apply le_trans _ hsum
  apply le_of_eq
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    obtain ⟨u,v⟩ := ha x hx
    have ht : ∀ i ∈ label N (a x), ∀ k ∈ label N (a x), i ≠ k → N < (i*k)^2 := by
      rw [v]; simp
    rw [residual, thinRow _ _ (activeNZ _ _ _ u) w hw.1 hw.2 ht]
    change (f x)^2 = (1 + ∑ i ∈ label N (a x), w i)^2
    rw [v,sum_singleton]
  · refine sum_congr rfl fun z hz => ?_
    obtain ⟨u,v⟩ := hb z hz
    obtain ⟨lt,he⟩ := (mem_filter.mp hz).2
    have ht : ∀ i ∈ label N (b z), ∀ k ∈ label N (b z), i ≠ k → N < (i*k)^2 := by
      rw [v]
      simp only [mem_insert,mem_singleton]
      rintro i (rfl|rfl) k (rfl|rfl) hne
      · contradiction
      · exact big _ _ he
      · exact big _ _ (hs _ _ he)
      · contradiction
    rw [residual,thinRow _ _ (activeNZ _ _ _ u) w hw.1 hw.2 ht]
    change _ = (1 + ∑ i ∈ label N (b z), w i)^2
    rw [v,sum_insert (by simp [lt.ne]),sum_singleton]
    dsimp [f]
    ring
end Xinghan.Cover
