import Sieve

namespace Xinghan.Isolated
open Finset

abbrev Label := Finset ℕ

def cols (S Q : Label) : Finset Label :=
  ((S ∪ Q).image fun q => {q}) ∪ ((S ×ˢ Q).image fun z => {z.1,z.2})

def δ (C A : Label) : ℚ := if A = C then 1 else 0

def fee (S Q A : Label) : ℚ :=
  (∑ s ∈ S, δ {s} A) + (∑ q ∈ Q, δ {q} A) -
  ∑ s ∈ S, ∑ q ∈ Q, δ {s,q} A

def count (S A : Label) : ℚ := ∑ s ∈ S, if s ∈ A then 1 else 0

variable {S Q A C : Label} {s q N : ℕ}

theorem one_col (h : C ∈ cols S Q) :
    (∑ B ∈ (cols S Q).filter (fun B => B ⊆ A), δ C B) =
      if C ⊆ A then 1 else 0 := by
  simp [δ, h]

theorem eval :
    1 - (∑ B ∈ (cols S Q).filter (fun B => B ⊆ A), fee S Q B) =
      (1 - count S A) * (1 - count Q A) := by
  let T := (cols S Q).filter (fun B => B ⊆ A)
  have ss (s : ℕ) (hs : s ∈ S) : (∑ B ∈ T, δ {s} B) = if s ∈ A then 1 else 0 := by
    have h : ({s} : Label) ∈ cols S Q :=
      mem_union_left _ (mem_image.mpr ⟨s,mem_union_left _ hs,rfl⟩)
    simpa [T] using (one_col (A:=A) h)
  have qq (q : ℕ) (hq : q ∈ Q) : (∑ B ∈ T, δ {q} B) = if q ∈ A then 1 else 0 := by
    have h : ({q} : Label) ∈ cols S Q :=
      mem_union_left _ (mem_image.mpr ⟨q,mem_union_right _ hq,rfl⟩)
    simpa [T] using (one_col (A:=A) h)
  have sq (s : ℕ) (hs : s ∈ S) (q : ℕ) (hq : q ∈ Q) :
      (∑ B ∈ T, δ {s,q} B) = (if s ∈ A then 1 else 0) * (if q ∈ A then 1 else 0) := by
    have h : ({s,q} : Label) ∈ cols S Q :=
      mem_union_right _ (mem_image.mpr ⟨(s,q),mem_product.mpr ⟨hs,hq⟩,rfl⟩)
    dsimp [T]
    rw [one_col h]
    have eq : ({s,q} : Label) ⊆ A ↔ s ∈ A ∧ q ∈ A := by
      constructor
      · intro hsub
        exact ⟨hsub (by simp),hsub (by simp)⟩
      · rintro ⟨h1,h2⟩ p hp
        rcases mem_insert.mp hp with e|e
        · rwa [e]
        · rwa [mem_singleton.mp e]
    by_cases h1 : s ∈ A <;> by_cases h2 : q ∈ A <;> simp [eq,h1,h2]
  have singleS : (∑ B ∈ T, ∑ s ∈ S, δ {s} B) = count S A := by
    rw [sum_comm]
    exact sum_congr rfl ss
  have singleQ : (∑ B ∈ T, ∑ q ∈ Q, δ {q} B) = count Q A := by
    rw [sum_comm]
    exact sum_congr rfl qq
  have both : (∑ B ∈ T, ∑ s ∈ S, ∑ q ∈ Q, δ {s,q} B) = count S A * count Q A := by
    rw [sum_comm, count, count, sum_mul]
    refine sum_congr rfl fun s hs => ?_
    rw [sum_comm, mul_sum]
    exact sum_congr rfl (sq s hs)
  change 1 - (∑ B ∈ T, fee S Q B) = _
  simp only [fee, sum_sub_distrib, sum_add_distrib, singleS, singleQ, both]
  ring

theorem isolated_zero (rows : Finset ℕ) (hN : 0 < N)
    (hv : ∀ p ∈ S ∪ Q, Nat.Prime p ∧ p^3 ≤ N)
    (dis : Disjoint S Q)
    (hp : ∀ s ∈ S, ∀ q ∈ Q, (s*q)^2 ≤ N)
    (hn : ∀ p ∈ rows, N-p ≠ 0)
    (hit : ∀ p ∈ rows,
       count S (small N (N-p)) = 1 ∨ count Q (small N (N-p)) = 1) :
    ∃ w, allowed N w ∧ energy N rows w = 0 := by
  have good (B : Label) (hb : B ∈ cols S Q) :
      B.Nonempty ∧ (∀ p ∈ B, Nat.Prime p ∧ p^3 ≤ N) ∧ (∏ p ∈ B, p)^2 ≤ N := by
    rcases mem_union.mp hb with h|h
    · obtain ⟨p,hl,rfl⟩ := mem_image.mp h
      have hc := hv p hl
      refine ⟨singleton_nonempty _, ?_, ?_⟩
      · simpa using hc
      rw [prod_singleton]
      exact le_trans (Nat.pow_le_pow_right hc.1.pos (by decide : 2 ≤ 3)) hc.2
    · obtain ⟨⟨s,q⟩,hl,rfl⟩ := mem_image.mp h
      obtain ⟨hs,hq⟩ := mem_product.mp hl
      have ne : s ≠ q := by
        intro e
        exact disjoint_left.mp dis hs (e.symm ▸ hq)
      change ({s,q} : Label).Nonempty ∧
        (∀ p ∈ ({s,q} : Label), Nat.Prime p ∧ p^3 ≤ N) ∧
        (∏ p ∈ ({s,q} : Label), p)^2 ≤ N
      refine ⟨insert_nonempty _ _, ?_, by rw [prod_pair ne]; exact hp s hs q hq⟩
      intro p hmem
      rcases mem_insert.mp hmem with e|e
      · subst p
        exact hv s (mem_union_left _ hs)
      · rw [mem_singleton.mp e]
        exact hv q (mem_union_right _ hq)
  obtain ⟨w,hw,hd,hr⟩ := realizeWeights N (cols S Q) (fee S Q) hN good
  refine ⟨w, ⟨hw,hd⟩, ?_⟩
  unfold energy
  refine sum_eq_zero fun p hrow => ?_
  rw [hr (N-p) (hn p hrow), eval]
  rcases hit p hrow with h|h <;> simp [h]


theorem neighboring_bound (U T : Finset ℕ) (μ ν a b : ℕ → ℚ) (c : ℕ → ℕ → ℚ)
    (hμ : ∀ u ∈ U, 0 ≤ μ u) (hν : ∀ t ∈ T, 0 ≤ ν t)
    (hu : ∑ u ∈ U, μ u = 1) (ht : ∑ t ∈ T, ν t = 1)
    (obs : ∀ u ∈ U, ∀ t ∈ T, a u + b t - c u t = 1) :
    1 / 3 ≤ (∑ u ∈ U, μ u * (a u)^2) + (∑ t ∈ T, ν t * (b t)^2) +
        ∑ u ∈ U, ∑ t ∈ T, μ u * ν t * (c u t)^2 := by
  have terms (u : ℕ) (i : u ∈ U) :
      1 / 3 ≤ (a u)^2 + (∑ t ∈ T, ν t * (b t)^2) +
        ∑ t ∈ T, ν t * (c u t)^2 := by
    have k (t : ℕ) (j : t ∈ T) :
        (1:ℚ) / 3 ≤ (a u)^2 + (b t)^2 + (c u t)^2 := by
      have e := congrArg (fun x : ℚ => x^2) (obs u i t j)
      nlinarith [sq_nonneg (a u - b t),sq_nonneg (a u + c u t),sq_nonneg (b t + c u t)]
    have r := sum_le_sum fun t j => mul_le_mul_of_nonneg_left (k t j) (hν t j)
    simp only [mul_add,sum_add_distrib, ← sum_mul,ht,one_mul] at r
    exact r
  have r := sum_le_sum fun u i => mul_le_mul_of_nonneg_left (terms u i) (hμ u i)
  simp only [mul_add,sum_add_distrib,← sum_mul,hu,one_mul] at r
  simp only [mul_assoc,← mul_sum]
  exact r

end Xinghan.Isolated

