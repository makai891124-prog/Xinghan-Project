import Rank
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Rank from a single binary observation in all translation contexts

The underlying group of records may have torsion. It is the quotient by the
periods of the response function that has to be torsion-free. Counts are taken
before forming the quotient, by comparing context-indexed binary traces.
-/

noncomputable section
namespace Fifth

variable {G : Type*} [AddCommGroup G] {r : ℕ}

/-- A trace retains the context at which each binary answer was obtained. -/
def allTrace (q : G → Bool) (x c : G) : Bool := q (x + c)

/-- The translations that no context can distinguish from zero. -/
def periodGroup (q : G → Bool) : AddSubgroup G where
  carrier := {x | ∀ c, q (x + c) = q c}
  zero_mem' := by intro c; rw [zero_add]
  add_mem' := by
    intro x y hx hy c
    rw [add_assoc, hx, hy]
  neg_mem' := by
    intro x hx c
    have h := hx (-x + c)
    rw [← add_assoc, add_neg_cancel, zero_add] at h
    exact h.symm

/-- Observational equivalence is precisely equality in the quotient by periods. -/
theorem trace_eq_iff (q : G → Bool) (x y : G) :
    (∀ c, q (x + c) = q (y + c)) ↔
      QuotientAddGroup.mk' (periodGroup q) x = QuotientAddGroup.mk' (periodGroup q) y := by
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_iff_sub_mem]
  constructor
  · intro h c
    have he := h (-y + c)
    rw [← add_assoc y, add_neg_cancel, zero_add] at he
    rw [sub_eq_add_neg, add_assoc]
    exact he
  · intro h c
    have he := h (y + c)
    rw [← add_assoc, sub_add_cancel] at he
    exact he

/-- A nonzero integer multiple can be invisible only if the record itself is. -/
def NoHiddenCycles (q : G → Bool) : Prop :=
  ∀ (x : G) (n : ℤ), n ≠ 0 → n • x ∈ periodGroup q → x ∈ periodGroup q

private theorem class_zero (q : G → Bool) (x : G) :
    QuotientAddGroup.mk' (periodGroup q) x = 0 ↔ x ∈ periodGroup q :=
  QuotientAddGroup.eq_zero_iff x

/-- The observational condition is exactly torsion-freeness of the observable group. -/
theorem observable_torsionFree (q : G → Bool) :
    NoHiddenCycles q ↔ Module.IsTorsionFree ℤ (G ⧸ periodGroup q) := by
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  constructor
  · intro h n y hy
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (periodGroup q) y
    by_cases hn : n = 0
    · exact Or.inl hn
    · apply Or.inr
      rw [class_zero]
      apply h x n hn
      rw [← class_zero, map_zsmul]
      exact hy
  · intro h x n hn hx
    rw [← class_zero, map_zsmul] at hx
    exact (class_zero q x).mp ((h n _ hx).resolve_left hn)

/-- Distinct answer functions on the latent coefficient box. -/
def traceCount (q : G → Bool) (A : Fin r → G) (n : ℕ) : ℕ := by
  classical
  exact ((coefficientBox r n).image
    (fun x => allTrace q (Fintype.linearCombination ℤ A x))).card

def TraceGrowth (q : G → Bool) (A : Fin r → G) (k : ℕ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, traceCount q A n ≤ C * (n+1)^k

def observedGen (q : G → Bool) (A : Fin r → G) (i : Fin r) : G ⧸ periodGroup q :=
  QuotientAddGroup.mk' (periodGroup q) (A i)

private theorem project_combination (q : G → Bool) (A : Fin r → G) (x : Fin r → ℤ) :
    QuotientAddGroup.mk' (periodGroup q) (Fintype.linearCombination ℤ A x) =
      Fintype.linearCombination ℤ (observedGen q A) x := by
  rw [Fintype.linearCombination_apply, map_sum, Fintype.linearCombination_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul]; rfl

theorem observedGen_span (q : G → Bool) {A : Fin r → G}
    (hA : Submodule.span ℤ (Set.range A) = ⊤) :
    Submodule.span ℤ (Set.range (observedGen q A)) = ⊤ := by
  rw [← Fintype.range_linearCombination, LinearMap.range_eq_top] at hA ⊢
  intro y
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (periodGroup q) y
  obtain ⟨x, rfl⟩ := hA z
  exact ⟨x, (project_combination q A x).symm⟩

/-- The count agrees at every radius, even before invoking generation or torsion-freeness. -/
theorem traceCount_eq (q : G → Bool) (A : Fin r → G) (n : ℕ) :
    traceCount q A n = historyCount (observedGen q A) n := by
  classical
  choose rep hrep using QuotientAddGroup.mk'_surjective (periodGroup q)
  let read := fun y => allTrace q (rep y)
  have hi : Function.Injective read := by
    intro a b h
    have he := (trace_eq_iff q (rep a) (rep b)).mp (congrFun h)
    rwa [hrep, hrep] at he
  have he : (fun x => allTrace q (Fintype.linearCombination ℤ A x)) =
      read ∘ Fintype.linearCombination ℤ (observedGen q A) := by
    funext x
    apply funext
    apply (trace_eq_iff q _ _).mpr
    rw [hrep, project_combination]
  rw [traceCount, historyCount, he, ← Finset.image_image,
    Finset.card_image_of_injective _ hi]
  congr 1
  ext z
  simp only [Finset.mem_image]

theorem traceGrowth_iff (q : G → Bool) (A : Fin r → G) (k : ℕ) :
    TraceGrowth q A k ↔ GrowthBound (observedGen q A) k := by
  simp only [TraceGrowth, GrowthBound, traceCount_eq]

/-- A rank-two observable quotient is characterized by the growth of traces. -/
theorem observable_rank_two (q : G → Bool) {A : Fin r → G}
    (hA : Submodule.span ℤ (Set.range A) = ⊤) (hn : NoHiddenCycles q) :
    (¬ TraceGrowth q A 1 ∧ TraceGrowth q A 2) ↔
      Nonempty ((G ⧸ periodGroup q) ≃+ ℤ × ℤ) := by
  have := (observable_torsionFree q).mp hn
  rw [traceGrowth_iff, traceGrowth_iff]
  exact growth_rank_two (observedGen_span q hA)

/-- With finite generation fixed, the cycle and growth tests together are necessary
and sufficient. No freeness or dimension is assumed for the underlying records. -/
theorem observable_criterion (q : G → Bool) {A : Fin r → G}
    (hA : Submodule.span ℤ (Set.range A) = ⊤) :
    (NoHiddenCycles q ∧ ¬ TraceGrowth q A 1 ∧ TraceGrowth q A 2) ↔
      Nonempty ((G ⧸ periodGroup q) ≃+ ℤ × ℤ) := by
  constructor
  · exact fun h => (observable_rank_two q hA h.1).mp h.2
  · rintro ⟨e⟩
    have hn : NoHiddenCycles q := by
      apply (observable_torsionFree q).mpr
      apply Module.IsTorsionFree.of_smul_eq_zero
      intro n x h
      by_cases hz : n = 0
      · exact Or.inl hz
      · have he : n • e x = 0 := by rw [← map_zsmul, h, map_zero]
        exact Or.inr (e.injective ((smul_eq_zero.mp he).resolve_left hz |>.trans e.map_zero.symm))
    exact ⟨hn, (observable_rank_two q hA hn).mpr ⟨e⟩⟩

end Fifth

