import FiftyLimit
namespace Xinghan.Tones
open Finset Parity

variable {N p : ℕ}
def EvenFace (N p : ℕ) : Prop :=
  Squarefree (N-p) ∧ ((N-p).primeFactors.card = 2 ∨ (N-p).primeFactors.card = 4) ∧
    (lab N p).card ≤ 3

theorem of_even (hN : 27 < N) (hp : p ∈ activeRows N 3) (hf : EvenFace N p) :
    Shape N (lab N p) := by
  let A := lab N p
  let B := (N-p).primeFactors
  have sub : A ⊆ B := filter_subset _ _
  have pos : 0 < N := by omega
  have fac : (∏ q ∈ B, q) = N-p := Nat.prod_primeFactors_of_squarefree hf.1
  have v : (∏ q ∈ A, q)^3 ≤ N^A.card := by
    rw [← prod_pow, ← prod_const]
    exact prod_le_prod (fun q hq => (mem_filter.mp hq).2)
  have hid : N^(B.card-A.card) * (∏ q ∈ A, q)^3 ≤ N^3 := by
    have h : N^(B.card-A.card) ≤ (∏ q ∈ B \ A, q)^3 := by
      rw [← card_sdiff_of_subset sub, ← prod_const, ← prod_pow]
      apply prod_le_prod
      intro q hq
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
      exact le_of_lt (lt_of_not_ge fun he => h2 (mem_filter.mpr ⟨h1,he⟩))
    apply le_trans (Nat.mul_le_mul_right _ h)
    rw [← mul_pow, prod_sdiff sub,fac]
    exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have sz : B.card = 2 ∨ B.card = 4 := hf.2.1
  have ab := card_le_card sub
  refine ⟨hf.2.2,?_,?_⟩
  · intro ha
    change A.card = 2 at ha
    rcases sz with e|e
    · have eq := eq_of_subset_of_card_le sub (by omega)
      rw [ha,eq,fac] at v
      have hw := (mem_filter.mp (mem_filter.mp hp).1).2.2.2
      have lo : N ≤ 3*(N-p) := by omega
      have bad : N*N^2 ≤ 27*N^2 := by
        calc
          _ = N^3 := by ring
          _ ≤ (3*(N-p))^3 := Nat.pow_le_pow_left lo _
          _ = 27*(N-p)^3 := by ring
          _ ≤ _ := Nat.mul_le_mul_left 27 v
      exact False.elim (hN.not_ge (le_of_mul_le_mul_right bad (by positivity)))
    · rw [show B.card - A.card = 2 by omega,show N^3 = N^2*N by ring] at hid
      have h : (∏ q ∈ A, q)^3 ≤ N := le_of_mul_le_mul_left hid (by positivity)
      change (∏ q ∈ A, q)^2 ≤ N
      by_cases z : (∏ q ∈ A, q) = 0
      · simp [z]
      exact le_trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero z) (by decide : 2 ≤ 3)) h
  · intro ha
    change A.card = 3 at ha
    rw [show B.card - A.card = 1 by omega,pow_one,show N^3 = N*N^2 by ring] at hid
    exact le_of_mul_le_mul_left hid pos

theorem even_limit (hN : 27 < N) (I : Finset ℕ) (sub : I ⊆ activeRows N 3)
    (good : ∀ p ∈ I, EvenFace N p) (hi : I.card < 50) :
    ∃ w, allowed N w ∧ energy N I w < 2 :=
  fewer_than_fifty (by omega) I sub (fun p hp => of_even hN (sub hp) (good p hp)) hi

end Xinghan.Tones
