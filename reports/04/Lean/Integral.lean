import Dynamics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Integral cut prices

Pairwise integrability suffices. The orientation of a row may even be
nonmeasurable, since fixing a reference answer recovers a measurable version
of its unordered partition. No finiteness assumption is placed on the
underlying measure or on the mass of constant rows.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical

namespace Fourth

variable {X : Type} {Ω : Type*} [MeasurableSpace Ω]

private theorem cut_map {Y : Type} (q : X → Bool) (t : Y → X) (l : List Y) :
    cut q (l.map t) = cut (q ∘ t) l := by
  simp [cut, List.mem_map]

private theorem fee_sum {ι : Type} (s : Finset ι) {g : ι → List X → ℝ}
    (hg : ∀ i, IsFee (g i)) : IsFee (fun l => ∑ i ∈ s, g i l) := by
  induction s using Finset.induction_on with
  | empty => simp; exact .zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (hg i) ih

private theorem orient (μ : Measure Ω) (q : Ω → X → Bool)
    (hi : ∀ x y, Integrable (fun ω => cut (q ω) [x,y]) μ) :
    ∃ p : Ω → X → Bool, (∀ x, AEMeasurable (fun ω => p ω x) μ) ∧
      ∀ ω l, cut (q ω) l = cut (p ω) l := by
  rcases isEmpty_or_nonempty X with h|h
  · exact ⟨q, fun x => isEmptyElim x, fun _ _ => rfl⟩
  let a := Classical.choice h
  let bit := fun r : ℝ => if r = 0 then false else true
  have hb : Measurable bit :=
    Measurable.ite measurableSet_eq measurable_const measurable_const
  let p := fun ω x => bit (cut (q ω) [a,x])
  refine ⟨p, fun x => hb.comp_aemeasurable (hi a x).aemeasurable, ?_⟩
  intro ω l
  have eq (x y : X) : q ω x ≠ q ω y ↔ p ω x ≠ p ω y := by
    cases ha : q ω a <;> cases hx : q ω x <;> cases hy : q ω y <;>
      norm_num [p, bit, cut, ha, hx, hy]
  simp only [cut, eq]

private theorem finite_patch [Fintype X] (μ : Measure Ω) (q : Ω → X → Bool)
    (hi : ∀ x y, Integrable (fun ω => cut (q ω) [x,y]) μ) :
    IsFee (fun l => ∫ ω, cut (q ω) l ∂μ) ∧
    ∀ l, Integrable (fun ω => cut (q ω) l) μ := by
  obtain ⟨p,hm,he⟩ := orient μ q hi
  have hmeas : AEMeasurable p μ := aemeasurable_pi_iff.mpr hm
  let block (r : X → Bool) := {ω | p ω = r}
  let w (r : X → Bool) := (block r).indicator (fun _ => (1 : ℝ))
  have hsum (l : List X) : (fun ω => cut (q ω) l) =
      (fun ω => ∑ r : X → Bool, w r ω * cut r l) := by
    funext ω
    simp [he, w, block, Set.indicator, ite_mul]
  have hint (l : List X) (r : X → Bool) :
      Integrable (fun ω => w r ω * cut r l) μ := by
    by_cases h : ∃ x ∈ l, ∃ y ∈ l, r x ≠ r y
    · have hc : cut r l = 1 := ite_eq_left h
      obtain ⟨x,_,y,_,hne⟩ := h
      have hr : cut r [x,y] = 1 := by
        unfold cut
        exact ite_eq_left ⟨x, by simp, y, by simp, hne⟩
      have hn : NullMeasurableSet (block r) μ :=
        hmeas.nullMeasurable (MeasurableSet.singleton r)
      refine ((hi x y).indicator₀ hn).congr (Eventually.of_forall ?_)
      intro ω
      by_cases hw : p ω = r
      · simp [he, hw, w, block, hr, hc]
      · simp [hw, w, block]
    · have hc : cut r l = 0 := ite_eq_right h
      simp [hc]
  refine ⟨?_, fun l => ?_⟩
  · have eq : (fun l => ∫ ω, cut (q ω) l ∂μ) =
        (fun l => ∑ r : X → Bool, (∫ ω, w r ω ∂μ) * cut r l) := by
      funext l
      rw [hsum l, integral_finsetSum _ (fun r _ => hint l r)]
      simp only [integral_mul_const]
    rw [eq]
    apply fee_sum (g := fun r l => (∫ ω, w r ω ∂μ) * cut r l)
    intro r
    exact .scale _ (integral_nonneg (Set.indicator_nonneg fun _ _ => zero_le_one)) (.atom r)
  · rw [hsum l]
    exact integrable_finsetSum _ (fun r _ => hint l r)

/-- Every finite sample has an integrable price as soon as every pair does.
The ambient site set need not be countable for this statement. -/
theorem integrable_cut (μ : Measure Ω) (q : Ω → X → Bool)
    (hi : ∀ x y, Integrable (fun ω => cut (q ω) [x,y]) μ) (l : List X) :
    Integrable (fun ω => cut (q ω) l) μ := by
  let Y := {x // x ∈ l}
  let p : Ω → Y → Bool := fun ω x => q ω x.1
  have hp (x y : Y) : Integrable (fun ω => cut (p ω) [x,y]) μ := by
    simpa [cut, p] using hi x.1 y.1
  have he : (fun ω => cut (q ω) l) = (fun ω => cut (p ω) l.attach) := by
    funext ω
    calc
      _ = cut (q ω) (l.attach.map Subtype.val) := by simp
      _ = _ := cut_map _ _ _
  rw [he]
  exact (finite_patch μ p hp).2 _

/-- The closed fee cone contains every integral of binary cuts over a
countable site set with integrable pair prices. -/
theorem IsFee.integral [Countable X] (μ : Measure Ω) (q : Ω → X → Bool)
    (hi : ∀ x y, Integrable (fun ω => cut (q ω) [x,y]) μ) :
    IsFee (fun l => ∫ ω, cut (q ω) l ∂μ) := by
  rcases isEmpty_or_nonempty X with h|h
  · let _ : Fintype X := Fintype.ofIsEmpty
    exact (finite_patch μ q hi).1
  obtain ⟨e,he⟩ := exists_surjective_nat X
  obtain ⟨j,hj⟩ := he.hasRightInverse
  let ptr (n : ℕ) (x : X) : Fin (n+1) :=
    ⟨min (j x) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let p (n : ℕ) (ω : Ω) (i : Fin (n+1)) := q ω (e i.val)
  have hp (n : ℕ) (x y : Fin (n+1)) :
      Integrable (fun ω => cut (p n ω) [x,y]) μ := by
    simpa [cut,p] using hi (e x.val) (e y.val)
  have cover (l : List X) :
      ∀ᶠ n in atTop, (l.map (ptr n)).map (fun i => e i.val) = l := by
    induction l with
    | nil => simp
    | cons x l ih =>
      filter_upwards [ih, eventually_ge_atTop (j x)] with n hn hnx
      simp only [List.map_cons, hn, List.cons.injEq, and_true]
      change e (min (j x) n) = x
      rw [min_eq_left hnx, hj x]
  refine .lim (f := fun n l => ∫ ω, cut (p n ω) (l.map (ptr n)) ∂μ)
    (fun n => (finite_patch μ (p n) (hp n)).1.pull (ptr n)) ?_
  intro l
  apply tendsto_const_nhds.congr'
  filter_upwards [cover l] with n hn
  have heq (ω : Ω) : cut (q ω) l = cut (p n ω) (l.map (ptr n)) := by
    calc
      _ = cut (q ω) ((l.map (ptr n)).map fun i => e i.val) := by rw [hn]
      _ = _ := cut_map _ _ _
  simp only [heq]

end Fourth
