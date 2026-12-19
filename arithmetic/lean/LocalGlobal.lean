import Observation
import Conjectures.Goldbach.Hpl18vTreeCounts
import Conjectures.Goldbach.Hpk18vSmallWitness

namespace Xinghan

def marginal (B H X : Finset ℕ) (u : Finset ℕ → ℕ) : ℕ :=
  ∑ Y ∈ B.powerset.filter (fun Y => Y ∩ H = X), u Y

/-- The overlap counts only need to agree on low-order joint tests and mass.
    P may be a certified superset of the two supports. -/
theorem compressedTree (n : ℕ) (W : ℕ → Finset ℕ) (p : ℕ → ℕ) (hn : 0 < n)
    (hp : ∀ i ∈ Finset.Ico 1 n, p i < i ∧
      W i ∩ ((Finset.range i).biUnion W) ⊆ W (p i))
    (m : ℕ → Finset ℕ → ℕ) (P : ℕ → Finset (Finset ℕ)) :
    let J := fun i => W i ∩ W (p i)
    let L := fun i X => marginal (W i) (J i) X (m i)
    let R := fun i X => marginal (W (p i)) (J i) X (m (p i))
    (∀ i ∈ Finset.Ico 1 n,
      ∅ ∈ P i ∧ (∀ X ∈ P i, X ⊆ J i) ∧
      (∀ X ∈ (J i).powerset, X ∉ P i → L i X = 0 ∧ R i X = 0) ∧
      ∀ B ∈ insert ∅ (queries (J i) (P i).card),
        obs (P i) (fun X => (L i X : ℚ)) B = obs (P i) (fun X => (R i X : ℚ)) B) →
    ∃ u : Finset ℕ → ℕ, ∀ i < n, ∀ X ∈ (W i).powerset,
      marginal ((Finset.range n).biUnion W) (W i) X u = m i X := by
  intro J L R h
  apply Conjectures.Goldbach.Hpl18vTreeCounts n W p hn hp m
  intro i hi X hx
  obtain ⟨h0,hs,hz,hq⟩ := h i hi
  change L i X = R i X
  by_cases hX : X ∈ P i
  · have he := sparseRecover (J i) (P i) h0 hs (fun A => (L i A : ℚ))
      (fun A => (R i A : ℚ)) (hq _ (Finset.mem_insert_self _ _))
      (fun B hb => hq B (Finset.mem_insert_of_mem hb)) X hX
    exact_mod_cast he
  · exact (hz X hx hX).1.trans (hz X hx hX).2.symm

def hit (F : Finset (Finset ℕ)) (X : Finset ℕ) := ∀ W ∈ F, (W ∩ X).Nonempty

/-- A minimal family preserving every answer on the given budget. -/
theorem minimalWitness (F : Finset (Finset ℕ)) (r b : ℕ)
    (hr : ∀ W ∈ F, W.card ≤ r) :
    ∃ G : Finset (Finset ℕ), G ⊆ F ∧ G.card ≤ Nat.choose (r+b) r ∧
      (∀ X : Finset ℕ, X.card ≤ b → (hit F X ↔ hit G X)) ∧
      (∀ H : Finset (Finset ℕ), H ⊆ F →
        (∀ X : Finset ℕ, X.card ≤ b → (hit F X ↔ hit H X)) → G.card ≤ H.card) := by
  classical
  obtain ⟨G,hg,hc,he⟩ := Conjectures.Goldbach.Hpk18vSmallWitness F r b hr
  let good := fun H => ∀ X : Finset ℕ, X.card ≤ b → (hit F X ↔ hit H X)
  let T := F.powerset.filter good
  have hg' : G ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hg, he⟩
  obtain ⟨K,hk,hmin⟩ := Finset.exists_min_image T Finset.card ⟨G,hg'⟩
  obtain ⟨hsub,ht⟩ := Finset.mem_filter.mp hk
  exact ⟨K, Finset.mem_powerset.mp hsub, (hmin _ hg').trans hc, ht,
    fun H hH hgood => hmin H (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hH,hgood⟩)⟩

end Xinghan
