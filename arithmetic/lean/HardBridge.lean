import Mathlib

namespace Xinghan

/-- The inductive uniqueness condition in the prime parallelogram problem. -/
def ParallelogramRigidity : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ∀ f : ℕ → ℤ,
      (∀ r : ℕ, r.Prime → f r = (r : ℤ)^2) →
      (∀ k : ℕ, k < m → f (2*k) = (2*(k : ℤ))^2) →
      (∀ p q : ℕ, p.Prime → q.Prime → q ≤ p →
        f (p+q) + f (p-q) = 2*f p + 2*f q) →
      f (2*m) = (2*(m : ℤ))^2

/-- Vertex k stands for 2k. The roots encode 0, the prime 2, and 2+2.
Each odd prime pair gives a reversible edge between the half-difference
and the half-sum. Membership records a finite path from a root. -/
inductive PrimeReach : ℕ → Prop
  | root (k : ℕ) (hk : k ≤ 2) : PrimeReach k
  | up (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hle : q ≤ p)
      (op : p % 2 = 1) (oq : q % 2 = 1) (h : PrimeReach ((p-q)/2)) :
      PrimeReach ((p+q)/2)
  | down (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hle : q ≤ p)
      (op : p % 2 = 1) (oq : q % 2 = 1) (h : PrimeReach ((p+q)/2)) :
      PrimeReach ((p-q)/2)

private theorem squarePair (p q : ℕ) (hle : q ≤ p) :
    ((↑(p+q : ℕ) : ℤ)^2 + (↑(p-q : ℕ) : ℤ)^2) =
    2*(p : ℤ)^2 + 2*(q : ℤ)^2 := by
  rw [Nat.cast_add, Nat.cast_sub hle]
  ring

theorem rigidity_of_reach (h : ∀ k, PrimeReach k) : ParallelogramRigidity := by
  intro m hm f hf hinit hpair
  have h0 : f 0 = 0 := by simpa using hinit 0 (by omega)
  have h2 := hf 2 Nat.prime_two
  have h4 := hpair 2 2 Nat.prime_two Nat.prime_two (by omega)
  norm_num [h0, h2] at h4
  have step (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hle : q ≤ p)
      (op : p % 2 = 1) (oq : q % 2 = 1) :
      f (2*((p+q)/2)) = (↑(2*((p+q)/2) : ℕ) : ℤ)^2 ↔
      f (2*((p-q)/2)) = (↑(2*((p-q)/2) : ℕ) : ℤ)^2 := by
    rw [show 2*((p+q)/2) = p+q by omega, show 2*((p-q)/2) = p-q by omega]
    have he := hpair p q hp hq hle
    rw [hf p hp, hf q hq, ← squarePair p q hle] at he
    omega
  have forced (k : ℕ) (hk : PrimeReach k) : f (2*k) = (↑(2*k : ℕ) : ℤ)^2 := by
    induction hk with
    | root k hk =>
      interval_cases k <;> norm_num [h0, h2, h4]
    | up p q hp hq hle op oq _ ih => exact (step p q hp hq hle op oq).mpr ih
    | down p q hp hq hle op oq _ ih => exact (step p q hp hq hle op oq).mp ih
  simpa using forced m (h m)

open scoped Classical

/-- On each component disjoint from the roots, the two parity classes
receive opposite errors. Odd inputs always have zero error. -/
private noncomputable def reachError (n : ℕ) : ℤ :=
  if n % 2 = 0 then
    if PrimeReach (n/2) then 0 else if (n/2) % 2 = 0 then 1 else -1
  else 0

private theorem reachError_prime (p : ℕ) (hp : p.Prime) : reachError p = 0 := by
  rcases hp.eq_two_or_odd with rfl | h
  · have h1 := PrimeReach.root 1 (by decide)
    norm_num [reachError, h1]
  · simp [reachError, h]

private theorem reachError_pair (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hle : q ≤ p) :
    reachError (p+q) + reachError (p-q) = 0 := by
  by_cases hq2 : q = 2
  · subst q
    rcases hp.eq_two_or_odd with rfl | hodd
    · have h0 := PrimeReach.root 0 (by decide)
      have h2 := PrimeReach.root 2 (by decide)
      norm_num [reachError, h0, h2]
    · have h₁ : (p+2) % 2 = 1 := by omega
      have h₂ : (p-2) % 2 = 1 := by omega
      simp [reachError, h₁, h₂]
  have oq := hq.eq_two_or_odd.resolve_left hq2
  have op := hp.eq_two_or_odd.resolve_left (by have := hq.two_le; omega)
  have he : PrimeReach ((p+q)/2) ↔ PrimeReach ((p-q)/2) :=
    ⟨PrimeReach.down p q hp hq hle op oq, PrimeReach.up p q hp hq hle op oq⟩
  simp only [reachError, he]
  split_ifs <;> omega

theorem reach_of_rigidity (h : ParallelogramRigidity) : ∀ k, PrimeReach k := by
  let f := fun n : ℕ => (n : ℤ)^2 + reachError n
  have hf (p : ℕ) (hp : p.Prime) : f p = (p : ℤ)^2 := by
    simp [f, reachError_prime p hp]
  have hpair (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hle : q ≤ p) :
      f (p+q) + f (p-q) = 2*f p + 2*f q := by
    rw [hf p hp, hf q hq, ← squarePair p q hle]
    dsimp only [f]
    have := reachError_pair p q hp hq hle
    omega
  intro k
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m ≤ 2
    · exact PrimeReach.root m hm
    have hinit (j : ℕ) (hj : j < m) : f (2*j) = (2*(j : ℤ))^2 := by
      simp [f, reachError, ih j hj]
    have he := h m (by omega) f hf hinit hpair
    by_contra hn
    simp [f, reachError, hn] at he
    split_ifs at he
    omega

theorem rigidity_iff_reach : ParallelogramRigidity ↔ ∀ k, PrimeReach k :=
  ⟨reach_of_rigidity, rigidity_of_reach⟩



/-- The left side of the prime parallelogram problem. -/
def BinaryGoldbach : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ p ∧ p+q = 2*m

/-- A Goldbach representation gives a direct downward step to a smaller vertex. -/
theorem reach_of_binary_goldbach (h : BinaryGoldbach) : ∀ k, PrimeReach k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m ≤ 2
    · exact PrimeReach.root m hm
    obtain ⟨p, q, hp, hq, hle, he⟩ := h m (by omega)
    have hq₀ := hq.two_le
    have op := hp.eq_two_or_odd.resolve_left (by omega)
    have oq := hq.eq_two_or_odd.resolve_left (by omega)
    have hd := ih ((p-q)/2) (by omega)
    have hu := PrimeReach.up p q hp hq hle op oq hd
    rwa [show (p+q)/2 = m by omega] at hu

/-- The remaining implication is exactly the passage from arbitrary finite
paths to a descending prime edge at every non-root vertex. -/
theorem bridge_residual :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔ ((∀ k, PrimeReach k) → BinaryGoldbach) := by
  rw [rigidity_iff_reach]
  exact ⟨fun h => h.mpr, fun h => ⟨reach_of_binary_goldbach, h⟩⟩

end Xinghan

theorem Xinghan.exactHardReduction : (by
  classical
  exact (∀ m : ℕ, 2 ≤ m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ p ∧ p + q = 2 * m) ↔
    (∀ m : ℕ, 2 ≤ m →
      ∀ (f : ℕ → ℤ),
        (∀ r : ℕ, r.Prime → f r = (r : ℤ) ^ 2) →
        (∀ k : ℕ, k < m → f (2 * k) = (2 * (k : ℤ)) ^ 2) →
        (∀ p q : ℕ, p.Prime → q.Prime → q ≤ p → f (p + q) + f (p - q) = 2 * f p + 2 * f q) →
        f (2 * m) = (2 * (m : ℤ)) ^ 2)) ↔ ((∀ k, Xinghan.PrimeReach k) → Xinghan.BinaryGoldbach) := Xinghan.bridge_residual
