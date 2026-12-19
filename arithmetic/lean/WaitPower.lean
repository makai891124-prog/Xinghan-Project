import WaitCover

namespace Xinghan.GapLift
open PrimeStep PeakDescent Orbit CutRange Finset Filter
open scoped Classical

variable {m B x : ℕ} {β θ C : ℝ}

/-- One true shifted pair at each point of the backward search. -/
def Small (β C : ℝ) : Prop :=
  ∀ x : ℕ, ¬Ground x → ∃ q, Shift x q ∧ (q:ℝ) ≤ C*(x:ℝ)^β

theorem real_cost (h : Small β C) (hc : 0 < C) (hb : 0 ≤ β) (B m : ℕ) :
    (cost B m : ℝ) ≤ ((scans B).card:ℝ) * (C*(B:ℝ)^β) := by
  have sub : cone B m ⊆ scans B := (filter_subset _ _).trans (dark_sub B)
  unfold cost
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _x ∈ cone B m, C*(B:ℝ)^β := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hx,hg⟩ := dm.mp (mem_filter.mp hx).1
      obtain ⟨q,e,b⟩ := h x hg
      have d : ((wait B x).card : ℝ) ≤ q := by exact_mod_cast delay_bound e B
      exact (d.trans b).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hx) hb) hc.le)
    _ = ((cone B m).card:ℝ) * (C*(B:ℝ)^β) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub) (by positivity)

/-- A power bound for the extra height of the two descending paths. -/
theorem budget (p : ∀ k, Plenty k) (f : FewBound) (ht : 83/641 < θ)
    (h : Small β C) (hc : 0 < C) (hb : 0 ≤ β) :
    ∃ D : ℝ, 0 < D ∧ ∀ B : ℕ, 1 ≤ B → ∀ m : ℕ,
      (m:ℝ) + D*(B:ℝ)^(θ+β) ≤ B → Meet B m := by
  obtain ⟨K,hk,hg⟩ := cumulative (seed_plenty p) f ht
  refine ⟨K*C,by positivity,fun B hx m hB => ?_⟩
  by_contra hn
  have a : (B:ℝ)+1 ≤ (m:ℝ)+(cost B m:ℝ) := by
    exact_mod_cast (show B+1 ≤ m+cost B m by have := lower hn;omega)
  have z : (cost B m:ℝ) ≤ (K*C)*(B:ℝ)^(θ+β) := by
    refine (real_cost h hc hb B m).trans ((mul_le_mul_of_nonneg_right (hg B hx)
      (by positivity : 0 ≤ C*(B:ℝ)^β)).trans ?_)
    rw [Real.rpow_add (by exact_mod_cast (show 0 < B by omega) : (0:ℝ)<B)]
    exact le_of_eq (by ring)
  linarith

theorem choose_height {D α : ℝ} (ha : α < 1) (m : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ (m:ℝ)+D*(B:ℝ)^α ≤ B := by
  obtain ⟨B,hk⟩ := (eventually_atTop.1
    (((tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2*D))))
  let r := B+2*m+1
  have hv : (0:ℝ)<r := by exact_mod_cast (show 0<r by unfold r;omega)
  have h' : 2*D ≤ (r:ℝ)^(1-α) := hk r (by unfold r;omega)
  have w := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (r:ℝ)^α)
  rw [←Real.rpow_add hv,sub_add_cancel,Real.rpow_one] at w
  have r' : (2:ℝ)*m ≤ r := by exact_mod_cast (show 2*m ≤ r by unfold r;omega)
  refine ⟨r,by unfold r;omega,?_⟩
  linarith

/-- No lower bound for the number of pairs at any fixed difference. -/
theorem all_meet (p : ∀ k, Plenty k) (f : FewBound)
    (h : Small β C) (hc : 0 < C) (hb : 0 ≤ β) (hu : β < 558/641) :
    ∀ m, ∃ B, Meet B m := by
  let θ : ℝ := ((83/641)+(1-β))/2
  have ht : 83/641 < θ := by unfold θ;linarith
  have hlt : θ+β < 1 := by unfold θ;linarith
  obtain ⟨D,_,hd⟩ := budget p f ht h hc hb
  intro m
  obtain ⟨B,hB,hm⟩ := choose_height (D:=D) hlt m
  exact ⟨B,hd B hB m hm⟩

theorem full (p : ∀ k, Plenty k) (f : FewBound)
    (h : Small β C) (hc : 0 < C) (hb : 0 ≤ β) (hu : β < 558/641) :
    ∀ x, PrimeReach x := by
  intro x
  obtain ⟨B,g⟩ := all_meet p f h hc hb hu x
  exact g.path.ambient

theorem cutoff (p : ∀ k, Plenty k) (f : FewBound)
    (hx : ¬PrimeReach x) (hc : 0 < C) (hb : 0 ≤ β) (hu : β < 558/641) :
    ∃ y, ¬Ground y ∧ ∀ q, Shift y q → C*(y:ℝ)^β < (q:ℝ) := by
  by_contra! n
  exact hx (full p f (fun y hy => n y hy) hc hb hu x)

end Xinghan.GapLift

