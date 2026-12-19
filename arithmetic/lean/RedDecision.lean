import RedErase

namespace Xinghan.Red
open Finset ArithmeticFunction

/-- Read every small-prime exponent as well as the complement modulo a
modulus chosen after these exponents are known. The centre N is fixed. -/
noncomputable def visible (N z q : ℕ) := if q^3 ≤ N then z.factorization q else 0

noncomputable def opinion (N : ℕ) (m : (ℕ → ℕ) → ℕ) (f : (ℕ → ℕ) → ℕ → ℕ)
    (p : ℕ) := f (visible N (N-p)) ((N-p) % m (visible N (N-p)))

theorem hidden {N d t : ℕ} (hd : d ≠ 0) (ht : t.Prime) (h : N < t^3) :
    visible N (d*t) = visible N d := by
  funext q
  unfold visible
  split
  · rename_i hq
    have hn : t ≠ q := by rintro rfl; exact h.not_ge hq
    rw [Nat.factorization_mul hd ht.ne_zero,Finsupp.add_apply,ht.factorization]
    simp [hn]
  · rfl

theorem indistinct {N p q d t u v : ℕ} (hd : d ≠ 0)
    (ht : t.Prime) (hu : u.Prime) (hv : v.Prime)
    (hT : N < t^3) (hU : N < u^3) (hV : N < v^3)
    (hp : N-p = d*t) (hq : N-q = d*(u*v))
    (m : (ℕ → ℕ) → ℕ) (f : (ℕ → ℕ) → ℕ → ℕ)
    (he : t % m (visible N d) = (u*v) % m (visible N d)) :
    opinion N m f p = opinion N m f q ∧
      cardFactors (N-p)%2 ≠ cardFactors (N-q)%2 := by
  constructor
  · have h : visible N (d*(u*v)) = visible N d := by
      rw [← mul_assoc,hidden (mul_ne_zero hd hu.ne_zero) hv hV,hidden hd hu hU]
    unfold opinion
    rw [hp,hq,hidden hd ht hT,h,Nat.mul_mod d t,he,← Nat.mul_mod]
  · rw [hp,hq,cardFactors_mul hd ht.ne_zero,
      cardFactors_mul hd (mul_ne_zero hu.ne_zero hv.ne_zero),
      cardFactors_mul hu.ne_zero hv.ne_zero,cardFactors_apply_prime ht,
      cardFactors_apply_prime hu,cardFactors_apply_prime hv]
    omega

/-- Count disjoint pairs even if many pairs yield the very same observation. -/
theorem obstruction (R : Finset ℕ) (g y : ℕ → ℕ) (P : Finset ℕ) (v : ℕ → ℕ)
    (hs : P ⊆ R) (hv : ∀ p ∈ P, v p ∈ R)
    (hi : Set.InjOn v (↑P)) (hd : Disjoint P (P.image v))
    (h : ∀ p ∈ P, g p = g (v p) ∧ y p ≠ y (v p)) :
    P.card ≤ (R.filter fun p => g p ≠ y p).card := by
  let F := fun p => if g p = y p then v p else p
  have ht : P.image F ⊆ R.filter fun p => g p ≠ y p := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨e,k⟩ := h p hp
    unfold F
    split
    · exact mem_filter.mpr ⟨hv p hp,by grind⟩
    · exact mem_filter.mpr ⟨hs hp,by assumption⟩
  have hin : Set.InjOn F (↑P) := by
    intro p hp q hq eq
    unfold F at eq
    split_ifs at eq
    · exact hi hp hq eq
    · exact (disjoint_left.mp hd hq (eq ▸ mem_image_of_mem v hp)).elim
    · exact (disjoint_left.mp hd hp (eq.symm ▸ mem_image_of_mem v hq)).elim
    · exact eq
  exact (card_image_of_injOn hin).ge.trans (card_le_card ht)

end Xinghan.Red
