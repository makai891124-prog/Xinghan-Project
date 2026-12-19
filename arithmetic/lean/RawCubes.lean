import SixPairs
namespace Xinghan.Parity
open Finset

/-- Prime partners with exactly one small label. Requiring the other
cofactor to be prime is sufficient, not necessary. -/
def companions (N j q : ℕ) := (windows N j).filter fun p =>
  (N-p) % q = 0 ∧ ((N-p)/q).Prime ∧ N < ((N-p)/q)^3

theorem companion_label {N j q p : ℕ} (hq : q ∈ primePool N)
    (hp : p ∈ companions N j q) : p ∈ activeRows N j ∧ lab N p = {q} := by
  obtain ⟨hpr,hq3⟩ := univ_mem.mp hq
  obtain ⟨hw,hd,hu,h₃⟩ := mem_filter.mp hp
  let r := (N-p)/q
  have e : N-p = q*r := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm
  have hl : lab N p = {q} := by
    unfold lab small
    rw [e,Nat.primeFactors_mul hpr.ne_zero hu.ne_zero,hpr.primeFactors,hu.primeFactors]
    ext a
    simp only [mem_filter,mem_union,mem_singleton]
    exact ⟨fun h => h.1.resolve_right (fun eq => h₃.not_ge (eq ▸ h.2)),
      fun eq => ⟨Or.inl eq,eq.symm ▸ hq3⟩⟩
  exact ⟨mem_filter.mpr ⟨hw,show lab N p ≠ ∅ by simp [hl]⟩,hl⟩

/-- All the witnesses in this criterion have an even number of prime
factors counted with multiplicity. The marker exactly sees two primes. -/
def cube_row (N p : ℕ) : Prop :=
  ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x ≠ y ∧ x^3 ≤ N ∧ y^3 ≤ N ∧
    N < (x*y)^2 ∧ N-p = x^3*y

theorem cube_label {N p : ℕ} (hp : cube_row N p) :
    (lab N p).card = 2 ∧ N < (∏ q ∈ lab N p, q)^2 := by
  obtain ⟨x,y,hx,hy,hn,hx3,hy3,hb,e⟩ := hp
  have hl : lab N p = {x,y} := by
    unfold lab small
    rw [e,Nat.primeFactors_mul (pow_ne_zero _ hx.ne_zero) hy.ne_zero,
        Nat.primeFactors_pow x (by decide),hx.primeFactors,hy.primeFactors]
    ext a
    simp only [mem_filter,mem_union,mem_singleton,mem_insert]
    exact ⟨fun h => h.1,fun h => ⟨h,by rcases h with rfl|rfl <;> assumption⟩⟩
  rw [hl]
  simp [hn,hb]

def reflected (N : ℕ) (D : Finset ℕ) (q : ℕ) :=
  (D.filter fun p => q ∣ N-p).card

def cube_supply (N j b : ℕ) : Prop :=
  ∃ D ⊆ windows N j, (∀ p ∈ D, cube_row N p) ∧ 2*b+4 ≤ D.card*b ∧
    ∀ q ∈ primePool N, b * reflected N D q ≤ (companions N j q).card

theorem raw_cap {N j b : ℕ} (hb : 0 < b) (h : cube_supply N j b) : capOK N j b := by
  obtain ⟨D,hs,hc,hsize,hu⟩ := h
  have hd : D ⊆ activeRows N j := by
    intro p hp
    have ht := (cube_label (hc p hp)).1
    refine mem_filter.mpr ⟨hs hp,show lab N p ≠ ∅ from ?_⟩
    intro he
    simp [he] at ht
  have hf : funding N j b D := by
    intro q hq
    have h1 : countIn N D {q} ≤ reflected N D q := by
      refine card_le_card fun p hp => ?_
      obtain ⟨hm,hq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hm,Nat.dvd_of_mem_primeFactors (mem_filter.mp
        (singleton_subset_iff.mp hq)).1⟩
    refine (Nat.mul_le_mul_left _ h1).trans ((hu _ hq).trans ?_)
    exact card_le_card fun p hp => mem_filter.mpr (companion_label hq hp)
  have hpos : 0 < D.card := Nat.pos_of_mul_pos_right (by omega : 0 < D.card*b)
  exact flat_witness hd hpos hb (fund_pairs (fun p hp => (cube_label (hc p hp)).1)
    (fun p hp => (cube_label (hc p hp)).2) hf) hsize

theorem raw_uniform (j K : ℕ) (hj : 3 ≤ j)
    (h : ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j →
      ∃ b, 0 < b ∧ cube_supply (2*m) j b) : ¬ Prepared := by
  rw [jointReduction]
  intro g
  obtain ⟨m,hm,hk,hn,h4,hs,hg,hf,hr⟩ := g j hj K
  obtain ⟨b,hb,hc⟩ := h m hm hk hn h4 hs hg hf
  apply (obstruction_iff (2*m) j (by omega)).mp _ hr
  exact (complete _ _ (by omega)).mpr (cap_energy (by omega) (raw_cap hb hc))

end Xinghan.Parity
