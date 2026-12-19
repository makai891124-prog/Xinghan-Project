import Mathlib
open Finset
namespace Xinghan.Eight
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I S : Finset ℕ} {z : ℕ → K} {A : ℕ → Finset ℕ} {i a b : ℕ}

def Covers (I : Finset ℕ) (z : ℕ → K) (A : ℕ → Finset ℕ) (S : Finset ℕ) :=
  ∀ i ∈ I, 0 < z i → (S ∩ A i).Nonempty

def Own (I : Finset ℕ) (z : ℕ → K) (A : ℕ → Finset ℕ) (S : Finset ℕ) :=
  ∀ a ∈ S, ∃ i ∈ I, 0 < z i ∧ S ∩ A i = {a}

omit [IsStrictOrderedRing K] in
theorem choose_cover (hne : ∀ i ∈ I, (A i).Nonempty) (z : ℕ → K) :
    ∃ S, Covers I z A S ∧ Own I z A S := by
  have ex : ∃ n : ℕ, ∃ S, Covers I z A S ∧ S.card = n := by
    refine ⟨_,I.biUnion A,?_,rfl⟩
    intro i hi _
    obtain ⟨a,ha⟩ := hne i hi
    exact ⟨a,mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hi,ha⟩,ha⟩⟩
  classical
  obtain ⟨S,hS,e⟩ := Nat.find_spec ex
  refine ⟨S,hS,?_⟩
  intro a ha
  have bad : ¬ Covers I z A (S.erase a) := by
    intro hh
    exact Nat.find_min ex (show (S.erase a).card < Nat.find ex by
      rw [← e];exact card_erase_lt_of_mem ha) ⟨_,hh,rfl⟩
  unfold Covers at bad
  push Not at bad
  obtain ⟨i,hi,hz,hn⟩ := bad
  have only (x) (hx : x ∈ S ∩ A i) : x = a := by
    by_contra h
    obtain ⟨u,v⟩ := mem_inter.mp hx
    have emp : (S.erase a ∩ A i) = ∅ := by simpa [nonempty_iff_ne_empty] using hn
    have m : x ∈ S.erase a ∩ A i := mem_inter.mpr ⟨mem_erase.mpr ⟨h,u⟩,v⟩
    simp [emp] at m
  obtain ⟨x,hx⟩ := hS i hi hz
  refine ⟨i,hi,hz,Subset.antisymm (fun y hy => mem_singleton.mpr (only y hy)) ?_⟩
  exact singleton_subset_iff.mpr ((only x hx) ▸ hx)

def hitSum (I : Finset ℕ) (z : ℕ → K) (P : ℕ → Prop) [DecidablePred P] : K :=
  ∑ i ∈ I, if P i then z i else 0

theorem flip {P : ℕ → Prop} [DecidablePred P] (h : hitSum I z P = 0)
    (hi : i ∈ I) (hp : P i) (hz : 0 < z i) :
    ∃ j ∈ I, P j ∧ z j < 0 := by
  by_contra! bad
  have p : ∀ j ∈ I, 0 ≤ if P j then z j else 0 := by
    intro j hj
    split
    · exact bad j hj ‹_›
    · exact le_rfl
  have e := (sum_eq_zero_iff_of_nonneg p).mp h i hi
  rw [ite_eq_left hp] at e
  exact hz.ne' e

theorem other {P : ℕ → Prop} [DecidablePred P] (h : hitSum I z P = 0)
    (hi : i ∈ I) (hp : P i) (hz : z i < 0) :
    ∃ j ∈ I, P j ∧ 0 < z j := by
  by_contra! bad
  have p : ∀ j ∈ I, (if P j then z j else 0) ≤ 0 := by
    intro j hj
    split
    · exact bad j hj ‹_›
    · exact le_rfl
  have e := (sum_eq_zero_iff_of_nonpos p).mp h i hi
  rw [ite_eq_left hp] at e
  exact hz.ne e

theorem exclude_hit (ha : hitSum I z (fun p => a ∈ A p) = 0)
    (hab : hitSum I z (fun p => a ∈ A p ∧ b ∈ A p) = 0) :
    hitSum I z (fun p => a ∈ A p ∧ b ∉ A p) = 0 := by
  unfold hitSum at *
  apply Eq.trans _ (show (∑ p ∈ I, if a ∈ A p then z p else 0) -
      (∑ p ∈ I, if a ∈ A p ∧ b ∈ A p then z p else 0) = 0 by linarith)
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by
    by_cases h : a ∈ A p <;> by_cases g : b ∈ A p <;> simp [h,g]

theorem exclusive_neg (o : Own I z A S) (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b)
    (hs : hitSum I z (fun p => a ∈ A p) = 0)
    (he : hitSum I z (fun p => a ∈ A p ∧ b ∈ A p) = 0) :
    ∃ p ∈ I, (a ∈ A p ∧ b ∉ A p) ∧ z p < 0 := by
  obtain ⟨x,hx,hz,hg⟩ := o a ha
  have hax : a ∈ S ∩ A x := hg.symm ▸ mem_singleton_self a
  have hbx : b ∉ A x := by
    intro h
    have hh := mem_inter.mpr ⟨hb,h⟩
    rw [hg] at hh
    exact ne (mem_singleton.mp hh).symm
  exact flip (exclude_hit hs he) hx ⟨(mem_inter.mp hax).2,hbx⟩ hz

omit [IsStrictOrderedRing K] in
theorem positive_count (o : Own I z A S) (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b)
    (ht : i ∈ I) (hz : 0 < z i) (hia : a ∈ A i) (hib : b ∈ A i) :
    S.card < (I.filter (fun p => 0 < z p)).card := by
  let P := I.filter (fun p => 0 < z p)
  let privateRows := (P.erase i).image (fun x => S ∩ A x)
  have h : S.image (fun y => ({y} : Finset ℕ)) ⊆ privateRows := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨p,hp,pos,eq⟩ := o y hy
    refine mem_image.mpr ⟨p,mem_erase.mpr ⟨?_,mem_filter.mpr ⟨hp,pos⟩⟩,eq⟩
    intro e
    subst p
    have g := mem_inter.mpr ⟨ha,hia⟩
    have k := mem_inter.mpr ⟨hb,hib⟩
    rw [eq] at g k
    exact ne ((mem_singleton.mp g).trans (mem_singleton.mp k).symm)
  have u := card_le_card h
  rw [card_image_of_injective _ (show Function.Injective (fun y : ℕ => ({y} : Finset ℕ)) by
    intro a b eq;simpa using eq)] at u
  exact lt_of_le_of_lt (u.trans card_image_le) (card_erase_lt_of_mem (mem_filter.mpr ⟨ht,hz⟩))

theorem block_of_three (o : Own I z A S) (size : I.card ≤ 7) (len : 3 < S.card)
    (hi : i ∈ I) (hz : z i < 0) (ha : a ∈ S ∩ A i) (hb : b ∈ S ∩ A i) (ne : a ≠ b)
    (hs : ∀ c, hitSum I z (fun p => c ∈ A p) = 0)
    (he : hitSum I z (fun p => a ∈ A p ∧ b ∈ A p) = 0) : False := by
  obtain ⟨sa,ia⟩ := mem_inter.mp ha
  obtain ⟨sb,ib⟩ := mem_inter.mp hb
  obtain ⟨j,hj,⟨ja,jb⟩,zj⟩ := other he hi ⟨ia,ib⟩ hz
  have pos := positive_count o sa sb ne hj zj ja jb
  obtain ⟨u,hu,⟨ua,ub⟩,zu⟩ := exclusive_neg o sa sb ne (hs a) he
  have he' : hitSum I z (fun p => b ∈ A p ∧ a ∈ A p) = 0 := by
    simpa only [hitSum,and_comm] using he
  obtain ⟨v,hv,⟨vb,va⟩,zv⟩ := exclusive_neg o sb sa ne.symm (hs b) he'
  have neg : 2 < (I.filter (fun p => ¬ 0 < z p)).card := by
    refine two_lt_card_iff.mpr ⟨i,u,v,mem_filter.mpr ⟨hi,not_lt.mpr hz.le⟩,
      mem_filter.mpr ⟨hu,not_lt.mpr zu.le⟩,mem_filter.mpr ⟨hv,not_lt.mpr zv.le⟩,?_,?_,?_⟩
    · exact fun e => ub (e ▸ ib)
    · exact fun e => va (e ▸ ia)
    · exact fun e => va (e ▸ ua)
  have t : (I.filter (fun p => 0 < z p)).card + (I.filter (fun p => ¬ 0 < z p)).card = I.card :=
    card_filter_add_card_filter_not _
  omega
end Xinghan.Eight
