import TwinCore
namespace Xinghan.TwinGate
open PrimeStep PeakDescent Orbit Absorb GapLift Finset
open scoped Classical
variable {B x y m q : ℕ} {θ K c : ℝ}

noncomputable def active (B : ℕ) :=
  (range (B+1)).filter fun x => ¬PrimeReach x ∧ Split x

theorem am : x ∈ active B ↔ x ≤ B ∧ ¬PrimeReach x ∧ Split x := by simp [active]

theorem blocked (h : ¬PrimeReach x) : ¬Ground x := fun g => h (g.cap le_rfl).ambient

theorem active_dark (B : ℕ) : active B ⊆ dark B := by
  intro x hx
  obtain ⟨b,n,_⟩ := am.mp hx
  exact dm.mpr ⟨b,blocked n⟩

theorem nonterminal (h : ¬PrimeReach x) (f : Fall y x) (g : y ≤ B) : y ∈ active B := by
  have hx : 2 < x := lt_of_not_ge (mt baseGround (blocked h))
  have l := f.lt
  refine am.mpr ⟨g,?_,(split_iff (by omega : 2 < y)).mpr ⟨x,f⟩⟩
  intro v
  obtain ⟨r,d⟩ := reach_iff.mp v
  exact h (Cap.down f d.le d).ambient

/-- Fees can be chosen deterministically or shared. One parent has unit capacity. -/
def Allocation (w : ℕ → ℕ → ℝ) :=
  (∀ r x, 0 ≤ w r x) ∧ ∀ r, ∑ x ∈ children r, w r x ≤ 1

noncomputable def credit (w : ℕ → ℕ → ℝ) (x : ℕ) :=
  ∑ r ∈ parents (6*x) x, w r x

noncomputable def equal (r _x : ℕ) := ((children r).card:ℝ)⁻¹

theorem equal_valid : Allocation equal := by
  refine ⟨fun r x => by unfold equal;positivity,fun r => ?_⟩
  unfold equal
  rw [sum_const,nsmul_eq_mul]
  by_cases h : (children r).card=0
  · simp [h]
  simp [h]

theorem payment {w : ℕ → ℕ → ℝ} (h : Allocation w) (B : ℕ) :
    ∑ x ∈ active B, credit w x ≤ ((active (6*B)).card:ℝ) := by
  let f (x r : ℕ) := if r ∈ parents (6*x) x then w r x else 0
  have row (x : ℕ) (hx : x ∈ active B) :
      credit w x = ∑ r ∈ active (6*B), f x r := by
    obtain ⟨l,n,_⟩ := am.mp hx
    have e : (active (6*B)).filter (fun r => r ∈ parents (6*x) x) = parents (6*x) x := by
      ext r
      simp only [mem_filter,and_iff_right_iff_imp]
      intro p
      obtain ⟨a,b⟩ := pm.mp p
      exact nonterminal n b (by omega)
    unfold f
    rw [←sum_filter,e]
    rfl
  have col (r : ℕ) : ∑ x ∈ active B, f x r ≤ 1 := by
    unfold f
    rw [←sum_filter]
    refine le_trans ?_ (h.2 r)
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact cm.mpr (pm.mp (mem_filter.mp hx).2).2
    exact fun x _ _ => h.1 r x
  rw [sum_congr rfl row,sum_comm]
  exact le_trans (sum_le_sum (fun r _ => col r)) (by simp)

def Supply (w : ℕ → ℕ → ℝ) (c : ℝ) :=
  ∀ x, ¬Ground x → Split x → c ≤ credit w x

theorem grow {w : ℕ → ℕ → ℝ} (a : Allocation w) (h : Supply w c) (B : ℕ) :
    c*((active B).card:ℝ) ≤ (active (6*B)).card := by
  have d : c*((active B).card:ℝ) = ∑ _x ∈ active B, c := by simp [mul_comm]
  rw [d]
  refine le_trans (sum_le_sum ?_) (payment a B)
  intro x hx
  obtain ⟨_,b,g⟩ := am.mp hx
  exact h _ (blocked b) g

theorem extinct {w : ℕ → ℕ → ℝ} (a : Allocation w) (h : Supply w c)
    (p : Thin θ K) (u : (6:ℝ)^θ < c) {B : ℕ} (g : 1 ≤ B) :
    (active B).card = 0 := by
  by_contra hn
  have v : 0 < (6:ℝ)^θ := by positivity
  have hc := v.trans u
  have ge (n : ℕ) : c^n ≤ ((active (6^n*B)).card:ℝ) := by
    induction n with
    | zero => simpa using (show (1:ℝ) ≤ (active B).card by exact_mod_cast
                  (show 1 ≤ (active B).card by omega))
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_assoc (6:ℕ)]
      exact (mul_le_mul_of_nonneg_left ih hc.le).trans (grow a h _)
  obtain ⟨n,b⟩ := pow_unbounded_of_one_lt (K*(B:ℝ)^θ) ((one_lt_div v).mpr u)
  have k : c^n ≤ K*((6^n*B:ℕ):ℝ)^θ :=
    (ge n).trans (le_trans (by exact_mod_cast card_le_card (active_dark _))
        (p _ (show 1 ≤ 6^n*B by exact Nat.mul_pos (by positivity) g)))
  push_cast at k
  rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul,
    mul_comm (n:ℝ),Real.rpow_mul_natCast] at k <;> norm_num
  rw [div_pow,lt_div_iff₀ (by positivity)] at b
  linarith

theorem all_reached {w : ℕ → ℕ → ℝ} (a : Allocation w) (h : Supply w c)
    (p : Thin θ K) (u : (6:ℝ)^θ < c)
    (one : ∀ m, Root m → ∃ q, Shift m q) : ∀ x, PrimeReach x := by
  intro x
  by_contra n
  have l : 2 < x := lt_of_not_ge (mt baseGround (blocked n))
  by_cases s : Split x
  · have v := card_pos.mpr (show (active x).Nonempty from ⟨x,am.mpr ⟨le_rfl,n,s⟩⟩)
    rw [extinct a h p u (by omega : 1 ≤ x)] at v
    omega
  obtain ⟨q,e⟩ := one x ⟨l,s⟩
  have v := card_pos.mpr (show (active (x+q)).Nonempty from
    ⟨x+q,nonterminal n (shift_edge e) le_rfl⟩)
  rw [extinct a h p u (by omega : 1 ≤ x+q)] at v
  omega

end Xinghan.TwinGate

