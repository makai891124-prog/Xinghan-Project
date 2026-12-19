import HiddenFaces

namespace Xinghan.Twelve
open Finset Parity Tones
variable {N p : ℕ} {A : Pattern}

def edges (N : ℕ) (A : Pattern) := (A.powersetCard 2).filter (fun B => (∏ q ∈ B, q)^2 ≤ N)

def Profile (k e : ℕ) : Prop :=
  (k=1 ∧ e=0) ∨ (k=2 ∧ e≤1) ∨ (k=3 ∧ 2≤e ∧ e≤3) ∨ (k=4 ∧ 3≤e ∧ e≤6)

def Even (N p : ℕ) : Prop :=
  Squarefree (N-p) ∧ ((N-p).primeFactors.card = 2 ∨ (N-p).primeFactors.card = 4)

theorem upper : (edges N A).card ≤ A.card.choose 2 :=
  (card_filter_le _ _).trans (card_powersetCard _ _).le

theorem lower_four (ha : A.card = 4) (h : (∏ q ∈ A, q) ≤ N) : 3 ≤ (edges N A).card := by
  let bad := (A.powersetCard 2).filter (fun B => ¬ (∏ q ∈ B, q)^2 ≤ N)
  have mono : bad.card ≤ (edges N A).card := by
    apply card_le_card_of_injOn (fun B => A \ B)
    · intro B hb
      obtain ⟨u,v⟩ := mem_filter.mp hb
      obtain ⟨sub,k⟩ := mem_powersetCard.mp u
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset sub,ha,k]⟩,?_⟩
      by_contra! e
      have hh := Nat.mul_lt_mul_of_lt_of_lt e (lt_of_not_ge v)
      rw [← mul_pow,prod_sdiff sub,← sq] at hh
      exact hh.not_ge (Nat.pow_le_pow_left h 2)
    · intro B hb C hc he
      dsimp only at he
      have b := (mem_powersetCard.mp (mem_filter.mp hb).1).1
      have c := (mem_powersetCard.mp (mem_filter.mp hc).1).1
      ext q
      constructor
      · intro i
        by_contra j
        have : q ∈ A \ C := mem_sdiff.mpr ⟨b i,j⟩
        rw [← he] at this
        exact (mem_sdiff.mp this).2 i
      · intro i
        by_contra j
        have : q ∈ A \ B := mem_sdiff.mpr ⟨c i,j⟩
        rw [he] at this
        exact (mem_sdiff.mp this).2 i
  have hh : (edges N A).card + bad.card = (A.powersetCard 2).card :=
    card_filter_add_card_filter_not _
  rw [card_powersetCard,ha,show Nat.choose 4 2 = 6 from rfl] at hh
  omega

theorem lower_three (ha : A.card = 3) (hv : ∀ q ∈ A, q^3 ≤ N)
    (h : (∏ q ∈ A, q)^3 ≤ N^2) : 2 ≤ (edges N A).card := by
  by_cases all : ∀ B ∈ A.powersetCard 2, (∏ q ∈ B, q)^2 ≤ N
  · rw [edges,filter_true_of_mem all,card_powersetCard,ha];decide
  push Not at all
  obtain ⟨B,hb,v⟩ := all
  obtain ⟨sub,k⟩ := mem_powersetCard.mp hb
  have e : (A \ B).card = 1 := by rw [card_sdiff_of_subset sub,ha,k]
  obtain ⟨x,hx⟩ := card_eq_one.mp e
  have ax : x ∈ A ∧ x ∉ B := mem_sdiff.mp (by rw [hx]; simp)
  have f := prod_sdiff sub (f:=fun q : ℕ => q)
  rw [hx,prod_singleton] at f
  obtain ⟨y,z,hne,rfl⟩ := card_eq_two.mp k
  rw [prod_pair hne,← mul_assoc] at f
  rw [prod_pair hne] at v
  rw [← f] at h
  have sm := Tones.small h v
  have ny : x ≠ y := by intro g; exact ax.2 (by simp [g])
  have nz : x ≠ z := by intro g; exact ax.2 (by simp [g])
  have edge (t : ℕ) (n : x ≠ t) (u : t ∈ A) : ({x,t} : Pattern) ∈ edges N A := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset ax.1 (singleton_subset_iff.mpr u),card_pair n⟩,?_⟩
    rw [prod_pair n]
    exact Tones.cheap sm (hv t u)
  have ne : ({x,y} : Pattern) ≠ {x,z} := by
    intro g
    have : y ∈ ({x,z} : Pattern) := g ▸ (by simp : y ∈ ({x,y} : Pattern))
    simp [ny.symm,hne] at this
  rw [← card_pair ne]
  exact card_le_card (insert_subset (edge y ny (sub (by simp))) (singleton_subset_iff.mpr (edge z nz (sub (by simp)))))

theorem profile (hn : 27 < N) (hp : p ∈ activeRows N 3) (hf : Even N p) :
    Profile (lab N p).card (edges N (lab N p)).card := by
  have v := upper (N:=N) (A:=lab N p)
  have s : lab N p ⊆ (N-p).primeFactors := filter_subset _ _
  have h := card_le_card s
  have l : 0 < (lab N p).card := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_filter.mp hp).2)
  have b := hf.2
  rcases (show (lab N p).card = 1 ∨ (lab N p).card = 2 ∨ (lab N p).card = 3 ∨ (lab N p).card = 4 by omega) with k|k|k|k
  · rw [k] at v
    exact Or.inl ⟨k,Nat.eq_zero_of_le_zero v⟩
  · rw [k] at v
    exact Or.inr (Or.inl ⟨k,v⟩)
  · have g := Tones.of_even hn hp ⟨hf.1,hf.2,by omega⟩
    rw [k] at v
    exact Or.inr (Or.inr (Or.inl ⟨k,lower_three k (fun _ hq => (mem_filter.mp hq).2) (g.2.2 k),v⟩))
  · have e := eq_of_subset_of_card_le s (by omega)
    rw [k] at v
    refine Or.inr (Or.inr (Or.inr ⟨k,lower_four k ?_,v⟩))
    rw [e,Nat.prod_primeFactors_of_squarefree hf.1]
    exact Nat.sub_le _ _

end Xinghan.Twelve
