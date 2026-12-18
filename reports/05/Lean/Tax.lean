import Bridge
import First
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open Fourth Filter Topology MeasureTheory
noncomputable section
namespace Fifth

abbrev Gates := ℤ ⊕ ℤ
local instance : MeasurableSingletonClass Gates := by
  constructor
  intro a
  exact measurableSet_sum_iff.mpr ⟨(Set.to_countable _).measurableSet, (Set.to_countable _).measurableSet⟩

def gate (f : Site → ℤ) (j : ℤ) (x : Site) : Bool := decide (f x < j)
def probes : Gates → Site → Bool := Sum.elim (gate Prod.fst) (gate Prod.snd)
def witnessFee := charge Measure.count probes
def tax (x : ℂ) := |x.re| + |x.im|

private theorem gate_forward (g : Site → ℤ) (x y : Site) (h : g x ≤ g y) :
    HasSum (fun j => cut (gate g j) [x,y]) ((g y : ℝ) - g x) := by
  let F := fun j => cut (gate g j) [x,y]
  let a := Finset.Ioc (g x) (g y)
  have hs : HasSum F (∑ j ∈ a, F j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    simp only [a,Finset.mem_Ioc] at hj
    have he : gate g j x = gate g j y := by
      simp [gate]; omega
    simp [F,cut,he]
  have heq : ∑ j ∈ a, F j = ∑ _j ∈ a, (1:ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hj
    have he : gate g j x ≠ gate g j y := by simp [gate,h1,not_lt.mpr h2]
    exact ite_eq_left ⟨x,by simp,y,by simp,he⟩
  rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one, ← Int.cast_natCast,
      Int.card_Ioc_of_le _ _ h, Int.cast_sub] at hs
  exact hs

theorem gates_sum (g : Site → ℤ) (x y : Site) :
    HasSum (fun j => cut (gate g j) [x,y]) |(g x:ℝ) - g y| := by
  rcases le_total (g x) (g y) with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    exact gate_forward g x y h
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    simp_rw [fun j => (IsFee.atom (gate g j)).sym x y]
    exact gate_forward g y x h

theorem witness_sum (x y : Site) :
    HasSum (fun j => cut (probes j) [x,y]) (tax (embed x - embed y)) := by
  have he : (|(x.1:ℝ)-y.1| + |(x.2:ℝ)-y.2|) =
      tax (embed x - embed y) := by simp [tax,embed]
  rw [← he]
  exact (HasSum.sum (f := fun j => cut (probes j) [x,y])
    (gates_sum Prod.fst x y) (gates_sum Prod.snd x y))

theorem witness_integrable (x y : Site) :
    Integrable (fun j => cut (probes j) [x,y]) Measure.count :=
  integrable_count_iff.mpr (witness_sum x y).summable.norm

theorem witness_pair (x y : Site) :
    witnessFee [x,y] = tax (embed x - embed y) := by
  unfold witnessFee charge
  rw [integral_countable (witness_integrable x y)]
  simpa [measureReal_def] using (witness_sum x y).tsum_eq

theorem witness_ok : Admissible witnessFee := by
  refine ⟨IsFee.integral _ _ witness_integrable, ?_, ?_⟩
  · intro x y
    rw [witness_pair,witness_pair,emb0,sub_zero,emb_sub]
  · refine ⟨(1,0),1,one_pos,?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [witness_pair,emb0,sub_zero,emb_nsmul,emb1]
    simp [tax,nsmul_eq_mul,hn.ne']

theorem half_pair (x y : ℂ) : hullHalfPerim [x,y] = dist x y := by
  have hh : IsFee (rounded taxicab) := taxicab_seed.fee.pull snap
  have ht := tendsto_hull_all (fun n => hh.priced (step 2) n)
    (price_limit (by decide : 2 ≤ 2) taxicab_seed) [x,y]
  exact tendsto_nhds_unique ht (price_limit (by decide : 2 ≤ 2) taxicab_seed x y)

end Fifth
