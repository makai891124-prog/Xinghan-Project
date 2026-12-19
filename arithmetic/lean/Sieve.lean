import Observation
import Weights

namespace Xinghan

def patterns (N : ℕ) (Z : Finset ℕ) : Finset (Finset ℕ) :=
  insert ∅ (Z.image fun p => small N (N-p))

/-- Only tests occurring inside an observed pattern are relevant. -/
def pool (N : ℕ) (Z : Finset ℕ) :=
  (patterns N Z).biUnion (fun A => queries A (patterns N Z).card)

def affordable (N : ℕ) (Z : Finset ℕ) : Prop :=
  ∀ B ∈ pool N Z, (∏ p ∈ B, p)^2 ≤ N

def allowed (N : ℕ) (w : ℕ →₀ ℚ) : Prop :=
  w 1 = 1 ∧ ∀ d ∈ w.support, d ^ 2 ≤ N ∧ Squarefree d ∧
    ∀ r ∈ d.primeFactors, r ^ 3 ≤ N

def energy (N : ℕ) (Z : Finset ℕ) (w : ℕ →₀ ℚ) : ℚ :=
  ∑ p ∈ Z, (∑ d ∈ (N-p).divisors, w d)^2

theorem affordable_exact (N : ℕ) (Z : Finset ℕ) (hN : 0 < N)
    (hz : ∀ p ∈ Z, N-p ≠ 0) (ha : affordable N Z) :
    ∃ w : ℕ →₀ ℚ, allowed N w ∧
      (∀ p ∈ Z, (∑ d ∈ (N-p).divisors, w d) = if small N (N-p) = ∅ then 1 else 0) ∧
      energy N Z w = ((Z.filter (fun p => small N (N-p) = ∅)).card : ℚ) ∧
      ∀ v, allowed N v → energy N Z w ≤ energy N Z v := by
  let P := patterns N Z
  let I := P.biUnion id
  have hp : ∅ ∈ P := Finset.mem_insert_self _ _
  have hs : ∀ A ∈ P, A ⊆ I := fun A hA _ hx => Finset.mem_biUnion.mpr ⟨A,hA,hx⟩
  let f := fun A : Finset ℕ => if A = ∅ then (0 : ℚ) else 1
  obtain ⟨c,hc⟩ := Conjectures.Goldbach.Hpi18vPatternDegree I P hp hs f (by simp [f])
  have hpool : ∀ B ∈ pool N Z, B.Nonempty ∧ (∀ p ∈ B, Nat.Prime p ∧ p^3 ≤ N) ∧
      (∏ p ∈ B, p)^2 ≤ N := by
    intro B hb
    obtain ⟨A,hA,hBA⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨hsub,hn,_⟩ := Finset.mem_filter.mp hBA
    refine ⟨hn, ?_, ha B hb⟩
    intro p hpb
    have hpa := Finset.mem_powerset.mp hsub hpb
    rcases Finset.mem_insert.mp hA with h | h
    · subst A
      simp at hpa
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hpa
      exact ⟨Nat.prime_of_mem_primeFactors h1,h2⟩
  obtain ⟨w,h1,hw,he⟩ := realizeWeights N (pool N Z) c hN hpool
  have hres : ∀ p ∈ Z, (∑ d ∈ (N-p).divisors, w d) =
      if small N (N-p) = ∅ then 1 else 0 := by
    intro p hpz
    let A := small N (N-p)
    have hA : A ∈ P := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hpz)
    have hq : (pool N Z).filter (fun B => B ⊆ A) = queries A P.card := by
      ext B
      constructor
      · intro hb
        obtain ⟨hb,hba⟩ := Finset.mem_filter.mp hb
        obtain ⟨C,_,hbC⟩ := Finset.mem_biUnion.mp hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hba,(Finset.mem_filter.mp hbC).2⟩
      · intro hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A,hA,hb⟩,
          Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1⟩
    rw [he _ (hz p hpz), hq]
    have hval : f A = ∑ B ∈ queries A P.card, c B := hc A hA
    rw [← hval]
    change 1 - f A = if A = ∅ then 1 else 0
    by_cases h : A = ∅ <;> simp [f,h]
  have heq : energy N Z w = ((Z.filter (fun p => small N (N-p) = ∅)).card : ℚ) := by
    calc
      _ = ∑ p ∈ Z, if small N (N-p) = ∅ then (1 : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun p hpz => ?_
        rw [hres p hpz]
        split <;> norm_num
      _ = _ := by rw [← Finset.sum_filter]; simp
  exact ⟨w,⟨h1,hw⟩,hres,heq,fun v hv =>
    heq.le.trans (energyFloor N Z hz v hv.1 hv.2)⟩

end Xinghan
