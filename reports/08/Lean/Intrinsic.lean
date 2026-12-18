import FrameCovariant
import HistoryLimit

open Fourth Filter Topology
noncomputable section
namespace Sixth.Frame

/-- Both signs of a lattice shear preserve every zero-marker experiment
provided histories and contexts are carried along together. -/
def shear (k : ℤ) : Site ≃+ Site where
  toFun x := (x.1 + k*x.2,x.2)
  invFun x := (x.1 - k*x.2,x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp; ring

theorem zero_context (T : Site ≃+ Site) (x c : Site) :
    T x + T c = 0 ↔ x + c = 0 := by
  rw [← map_add,map_eq_zero_iff T T.injective]

theorem no_static (J : Site →+ Site) (hJ : ∀ x, J (J x) = -x) :
    ¬ ∀ T : Site ≃+ Site, ∀ x, index J (T x) = index J x := by
  intro h
  let e : Site := (1,0)
  let f : Site := (0,1)
  have h₁ : index J (f+e) = index J f := h (shear 1) f
  have h₂ : index J (f-e) = index J f := by
    rw [show f-e = shear (-1) f from by ext <;> simp [shear,f,e]]
    exact h (shear (-1)) f
  have h₀ := parallelogram J hJ f e
  have hz := (index_zero J hJ e).mp (by omega)
  exact (by decide : ((1,0) : Site) ≠ 0) hz

def inChart (J : Site →+ Site) (u : Site) (x : Site) := x.1 • u + x.2 • J u

theorem chart_sq (J : Site →+ Site) (hJ : ∀ x, J (J x) = -x) (u : Site)
    (hu : index J u = 1) (x : Site) :
    (index J (inChart J u x) : ℝ) = ‖embed x‖ ^ 2 := by
  rw [inChart,index_formula J hJ,hu,one_mul,Complex.sq_norm,Complex.normSq_apply]
  simp [embed,pow_two]

theorem chart_turn (J : Site →+ Site) (hJ : ∀ x, J (J x) = -x) (u x : Site) :
    inChart J u (turn x) = J (inChart J u x) := by
  simp only [inChart,turn,map_add,map_zsmul,hJ,neg_smul,smul_neg]
  rw [add_comm]

/-- The pair limit, measured in any chart carried by a unit of J, is
the square root of the index. -/
theorem intrinsic_limit (J : Site →+ Site) (hJ : ∀ x, J (J x) = -x) (u : Site)
    (hu : index J u = 1) {s : ℕ → Batch} (hs : EvenDies s)
    {d : List Site → ℝ} (hd : Admissible d) (x : Site) :
    Tendsto (fun n => (s n).bill d [x,0] / (s n).bill d reference) atTop
      (𝓝 (Real.sqrt (index J (inChart J u x) : ℝ))) := by
  rw [chart_sq J hJ u hu,Real.sqrt_sq (norm_nonneg _)]
  simpa only [List.map_cons,List.map_nil,emb0,Fifth.half_pair,dist_zero_right]
    using ((history_closure s).mpr hs d hd).2 [x,0]

end Sixth.Frame
