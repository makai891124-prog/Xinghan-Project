import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Growth detects rank without a marked pair

A finite list of generators may contain repetitions and relations. Count the
distinct group elements with coefficients in the integer cube of radius n.
Changing the list of generators only changes the radius by a constant factor.
For finitely generated torsion-free abelian groups the least natural polynomial
growth bound therefore equals the rank over the integers.
-/

open Module
noncomputable section
namespace Fifth

variable {G : Type*} [AddCommGroup G] {r d : ℕ}

/-- The symmetric integer cube, including radius zero and dimension zero. -/
def coefficientBox (r n : ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) (n : ℤ)

theorem mem_coefficientBox {n : ℕ} {x : Fin r → ℤ} :
    x ∈ coefficientBox r n ↔ ∀ i, (x i).natAbs ≤ n := by
  simp only [coefficientBox, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' (fun i => by omega)

theorem card_coefficientBox (r n : ℕ) :
    (coefficientBox r n).card = (2*n+1)^r := by
  rw [coefficientBox, Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

/-- Count distinct observable states represented by bounded integer combinations. -/
def historyCount (A : Fin r → G) (n : ℕ) : ℕ := by
  classical
  exact ((coefficientBox r n).image (Fintype.linearCombination ℤ A)).card

/-- Polynomial upper bound of degree k, including all finite radii. -/
def GrowthBound (A : Fin r → G) (k : ℕ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, historyCount A n ≤ C * (n+1)^k

private theorem coefficients_onto {A : Fin r → G}
    (hA : Submodule.span ℤ (Set.range A) = ⊤) :
    Function.Surjective (Fintype.linearCombination ℤ A) :=
  LinearMap.range_eq_top.mp ((Fintype.range_linearCombination ℤ A).trans hA)

/-- Write each entry of A using the generators B. A single scale works for all radii. -/
theorem historyCount_compare (A : Fin r → G) (B : Fin d → G)
    (hB : Submodule.span ℤ (Set.range B) = ⊤) :
    ∃ L : ℕ, ∀ n : ℕ, historyCount A n ≤ historyCount B (L*n) := by
  classical
  choose M hM using fun i => coefficients_onto hB (A i)
  let L := Finset.univ.sup (fun j : Fin d => ∑ i, (M i j).natAbs)
  refine ⟨L, fun n => Finset.card_le_card ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_image.mpr ⟨∑ i, x i • M i, ?_, ?_⟩
  · apply mem_coefficientBox.mpr
    intro j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, n * (M i j).natAbs := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul_right _ (mem_coefficientBox.mp hx i)
      _ = (∑ i, (M i j).natAbs) * n := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ L * n := Nat.mul_le_mul_right _
        (Finset.le_sup (f := fun j : Fin d => ∑ i, (M i j).natAbs) (Finset.mem_univ j))
  · rw [map_sum, Fintype.linearCombination_apply ℤ A]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hM i]

private theorem transfer_bound (A : Fin r → G) (B : Fin d → G)
    (hB : Submodule.span ℤ (Set.range B) = ⊤) (k : ℕ) (hb : GrowthBound B k) :
    GrowthBound A k := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨L, hL⟩ := historyCount_compare A B hB
  refine ⟨C * (L+1)^k, fun n => (hL n).trans ((hC _).trans ?_)⟩
  rw [mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

/-- Independence of the generating family needs neither freeness nor torsion-freeness. -/
theorem growth_invariant {A : Fin r → G} {B : Fin d → G}
    (hA : Submodule.span ℤ (Set.range A) = ⊤)
    (hB : Submodule.span ℤ (Set.range B) = ⊤) (k : ℕ) :
    GrowthBound A k ↔ GrowthBound B k :=
  ⟨transfer_bound B A hA k, transfer_bound A B hB k⟩

theorem basis_historyCount (b : Basis (Fin d) ℤ G) (n : ℕ) :
    historyCount b n = (2*n+1)^d := by
  classical
  have hi : Function.Injective (Fintype.linearCombination ℤ b) := by
    intro x y h
    apply b.equivFun.symm.injective
    simpa only [b.equivFun_symm_apply, Fintype.linearCombination_apply] using h
  rw [historyCount, Finset.card_image_of_injective _ hi, card_coefficientBox]

private theorem basis_growth (b : Basis (Fin d) ℤ G) (k : ℕ) :
    GrowthBound b k ↔ d ≤ k := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra! h
    have he := hC C
    rw [basis_historyCount] at he
    refine (lt_irrefl (C * (C+1)^k)) ?_
    calc
      _ < (C+1) * (C+1)^k :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self C) (Nat.pow_pos (Nat.succ_pos _))
      _ = (C+1)^(k+1) := by rw [pow_succ']
      _ ≤ (C+1)^d := Nat.pow_le_pow_right (Nat.succ_pos _) h
      _ ≤ (2*C+1)^d := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := he
  · intro h
    refine ⟨2^k, fun n => ?_⟩
    rw [basis_historyCount, ← mul_pow]
    exact (Nat.pow_le_pow_right (by omega) h).trans (Nat.pow_le_pow_left (by omega) _)


/-- For any finite generating family the least admissible degree is the rank.
Finite generation follows directly from the spanning hypothesis. -/
theorem growth_rank [Module.IsTorsionFree ℤ G] {A : Fin r → G}
    (hA : Submodule.span ℤ (Set.range A) = ⊤) (k : ℕ) :
    GrowthBound A k ↔ finrank ℤ G ≤ k := by
  have : Module.Finite ℤ G :=
    Module.Finite.of_surjective (Fintype.linearCombination ℤ A) (coefficients_onto hA)
  let b := finBasis ℤ G
  exact (growth_invariant hA b.span_eq k).trans (basis_growth b k)

/-- Growth above every linear bound and below a quadratic bound selects exactly
the free abelian group of rank two. The isomorphism need not be canonical. -/
theorem growth_rank_two [Module.IsTorsionFree ℤ G] {A : Fin r → G}
    (hA : Submodule.span ℤ (Set.range A) = ⊤) :
    (¬ GrowthBound A 1 ∧ GrowthBound A 2) ↔ Nonempty (G ≃+ ℤ × ℤ) := by
  rw [growth_rank hA 1, growth_rank hA 2]
  constructor
  · intro h
    have : Module.Finite ℤ G :=
      Module.Finite.of_surjective (Fintype.linearCombination ℤ A) (coefficients_onto hA)
    have hd : finrank ℤ G = 2 := by omega
    let b := finBasisOfFinrankEq ℤ G hd
    exact ⟨(b.equivFun.trans (LinearEquiv.finTwoArrow ℤ ℤ)).toAddEquiv⟩
  · rintro ⟨e⟩
    have hd : finrank ℤ G = 2 := by
      rw [e.toIntLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]
    omega

/-- The growth criterion can be stated without naming any instructions. -/
theorem intrinsic_rank_two (G : Type*) [AddCommGroup G] [AddGroup.FG G]
    [Module.IsTorsionFree ℤ G] :
    (∃ (r : ℕ) (A : Fin r → G), Submodule.span ℤ (Set.range A) = ⊤ ∧
      ¬ GrowthBound A 1 ∧ GrowthBound A 2) ↔ Nonempty (G ≃+ ℤ × ℤ) := by
  constructor
  · rintro ⟨r, A, hA, h⟩
    exact (growth_rank_two hA).mp h
  · intro e
    have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
    obtain ⟨r, A, hA⟩ := Module.Finite.exists_fin (R := ℤ) (M := G)
    exact ⟨r, A, hA, (growth_rank_two hA).mpr e⟩

end Fifth

