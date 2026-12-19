import TwoTones
namespace Xinghan.Tones
open Finset Parity

def Shape (N : ℕ) (A : Pattern) :=
  A.card ≤ 3 ∧ (A.card = 2 → (∏ p ∈ A, p)^2 ≤ N) ∧
    (A.card = 3 → (∏ p ∈ A, p)^3 ≤ N^2)

variable {N j : ℕ}

theorem price {A : Pattern} (hn : A.Nonempty) (hv : ∀ p ∈ A, p^3 ≤ N)
    (hs : Shape N A) : (value N A)^2 ≤ 1/25 := by
  have h1 := card_pos.mpr hn
  have h3 := hs.1
  rcases (show A.card = 1 ∨ A.card = 2 ∨ A.card = 3 by omega) with h|h|h
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h
    rw [one]; norm_num
  · have e := hs.2.1 h
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp h
    rw [prod_pair ne] at e
    rw [two ne]
    unfold edge
    rw [ite_eq_left e]
    split <;> norm_num
  · have e := hs.2.2 h
    obtain ⟨x,y,z,a,b,c,rfl⟩ := card_eq_three.mp h
    have hx := hv x (by simp)
    have hy := hv y (by simp)
    have hz := hv z (by simp)
    rw [prod_insert (by simp [a,b]),prod_pair c,← mul_assoc] at e
    by_cases hxy : (x*y)^2 ≤ N
    · by_cases hxz : (x*z)^2 ≤ N
      · by_cases hyz : (y*z)^2 ≤ N
        · exact (complete a b c hxy hxz hyz).le
        rw [missing a b c hy hz e (lt_of_not_ge hyz)]
        norm_num
      have f : (y*x*z)^3 ≤ N^2 := by rwa [mul_comm y x]
      rw [insert_comm x y,missing a.symm c b hx hz f (lt_of_not_ge hxz)]
      norm_num
    have f : (z*x*y)^3 ≤ N^2 := by
      rw [show z*x*y = x*y*z by ring]; exact e
    have u : ({x,y,z} : Pattern) = {z,x,y} := by ext; simp; tauto
    rw [u,missing b.symm c.symm a hx hy f (lt_of_not_ge hxy)]
    norm_num

theorem admissible {A : Pattern} (h : fee N A ≠ 0) (hv : ∀ p ∈ A, p^3 ≤ N) :
    A.Nonempty ∧ (∏ p ∈ A, p)^2 ≤ N := by
  by_cases u : A.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp u
    rw [prod_singleton]
    have h1 := hv x (by simp)
    refine ⟨singleton_nonempty _,?_⟩
    by_cases hx : x = 0
    · simp [hx]
    exact le_trans (Nat.pow_le_pow_right (by omega : 0 < x) (by decide : 2 ≤ 3)) h1
  · have g : A.card = 2 ∧ (∏ p ∈ A, p)^2 ≤ N := by
      by_contra he
      simp [fee,u,he] at h
    exact ⟨card_pos.mp (by omega),g.2⟩

theorem all_rows (hN : 0 < N) (I : Finset ℕ) (sub : I ⊆ activeRows N j)
    (good : ∀ p ∈ I, Shape N (lab N p)) :
    ∃ w, allowed N w ∧ energy N I w ≤ I.card / (25:ℚ) := by
  let T := I.biUnion (lab N)
  let Q := T.powerset.filter fun A => fee N A ≠ 0
  have hv (A : Pattern) (ha : A ∈ Q) : ∀ p ∈ A, p.Prime ∧ p^3 ≤ N := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_powerset.mp (mem_filter.mp ha).1 hp)
    exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  obtain ⟨w,hw,hd,hr⟩ := realizeWeights N Q (fee N) hN (by
    intro A ha
    obtain ⟨f,g⟩ := admissible (mem_filter.mp ha).2 (fun p hp => (hv A ha p hp).2)
    exact ⟨f,hv A ha,g⟩)
  refine ⟨w,⟨hw,hd⟩,?_⟩
  have step (p : ℕ) (hp : p ∈ I) : (∑ d ∈ (N-p).divisors, w d)^2 ≤ 1/25 := by
    have he := hr (N-p) (activeNZ N j _ (sub hp))
    have eq : (∑ B ∈ Q.filter (fun B => B ⊆ Xinghan.small N (N-p)), fee N B) =
        ∑ B ∈ (lab N p).powerset, fee N B := by
      apply sum_subset
      · exact fun B hb => mem_powerset.mpr (mem_filter.mp hb).2
      intro B hb hn
      by_contra hnz
      have inc : lab N p ⊆ T := fun q hq => mem_biUnion.mpr ⟨p,hp,hq⟩
      exact hn (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_powerset.mpr ((mem_powerset.mp hb).trans inc),hnz⟩,mem_powerset.mp hb⟩)
    rw [he,eq]
    exact price (nonempty_iff_ne_empty.mpr (mem_filter.mp (sub hp)).2)
      (fun _ h => (mem_filter.mp h).2) (good p hp)
  unfold energy
  apply le_trans (sum_le_sum step)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem fewer_than_fifty (hN : 0 < N) (I : Finset ℕ) (sub : I ⊆ activeRows N j)
    (good : ∀ p ∈ I, Shape N (lab N p)) (hi : I.card < 50) :
    ∃ w, allowed N w ∧ energy N I w < 2 := by
  obtain ⟨w,hw,h⟩ := all_rows hN I sub good
  have h' : (I.card:ℚ) < 50 := by exact_mod_cast hi
  exact ⟨w,hw,by linarith⟩

end Xinghan.Tones
