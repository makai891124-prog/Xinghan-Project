import TwinShare
namespace Xinghan.TwinGate
open PrimeStep PeakDescent Orbit Absorb GapLift Finset
open scoped Classical
variable {m x r B : ℕ} {θ K s : ℝ}

/-- An arbitrary radial mass, independent of the sharing rule. -/
def Balanced (w : ℕ → ℕ → ℝ) (v : ℕ → ℝ) :=
  ∀ x : ℕ, ¬Ground x → Split x →
    v x ≤ ∑ r ∈ parents (6*x) x, w r x * v r

theorem shortfall {w : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (alloc : Allocation w) (pay : Balanced w v) (hv : ∀ x, 0 ≤ v x)
    (old : m ∈ active B)
    (least : ∀ y, ¬PrimeReach y → Split y → m ≤ y) :
    v m ≤ ∑ r ∈ active (6*B) \ active B, v r := by
  let f (x r : ℕ) := if r ∈ parents (6*x) x then w r x else 0
  have incl : active B ⊆ active (6*B) := by
    intro x hx
    obtain ⟨b,n,t⟩ := am.mp hx
    exact am.mpr ⟨by omega,n,t⟩
  have row (x : ℕ) (hx : x ∈ active B) :
      v x ≤ ∑ r ∈ (active (6*B)).erase m, f x r * v r := by
    obtain ⟨l,n,t⟩ := am.mp hx
    have e : ((active (6*B)).erase m).filter (fun r => r ∈ parents (6*x) x) = parents (6*x) x := by
      ext r
      simp only [mem_filter,and_iff_right_iff_imp]
      intro p
      obtain ⟨a,b⟩ := pm.mp p
      exact mem_erase.mpr ⟨(lt_of_le_of_lt (least _ n t) b.lt).ne',
        nonterminal n b (by omega)⟩
    have g := pay _ (blocked n) t
    rw [←e,sum_filter] at g
    simpa only [f,ite_mul,zero_mul] using g
  have col (r : ℕ) : ∑ x ∈ active B, f x r * v r ≤ v r := by
    rw [←sum_mul]
    refine mul_le_of_le_one_left (hv r) ?_
    unfold f
    rw [←sum_filter]
    refine le_trans ?_ (alloc.2 r)
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact cm.mpr (pm.mp (mem_filter.mp hx).2).2
    exact fun x _ _ => alloc.1 r x
  have u := sum_le_sum row
  rw [sum_comm] at u
  have z := u.trans (sum_le_sum (fun r _ => col r))
  have h := sum_erase_add _ v (incl old)
  have a := sum_sdiff (f:=v) incl
  linarith

noncomputable def price (s : ℝ) (r : ℕ) := (r:ℝ)^(-s)

theorem no_active {w : ℕ → ℕ → ℝ}
    (a : Allocation w) (b : Balanced w (price s)) (p : Thin θ K)
    (t : 0 ≤ θ) (u : θ < s) :
    ∀ x, Split x → PrimeReach x := by
  by_contra! hn
  have bad : ∃ y, ¬PrimeReach y ∧ Split y := by
    obtain ⟨x,hx,n⟩ := hn
    exact ⟨x,n,hx⟩
  let m := Nat.find bad
  obtain ⟨n,g⟩ := Nat.find_spec bad
  have hm : 2 < m := lt_of_not_ge (mt baseGround (blocked n))
  have vp : 0 < price s m := by
    unfold price
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _
  have k := (tendsto_rpow_atTop (sub_pos.mpr u)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,l⟩ := Filter.eventually_atTop.1 (k.eventually
    (Filter.eventually_gt_atTop (K*(6:ℝ)^θ/price s m)))
  let B := N+m
  have mb : m ≤ B := by unfold B;omega
  have bp : 0 < B := by omega
  have br : (0:ℝ)<B := by exact_mod_cast bp
  have low := shortfall a b (fun x => Real.rpow_nonneg (by positivity) _)
    (am.mpr (show m ≤ B ∧ ¬PrimeReach m ∧ Split m from ⟨mb,n,g⟩))
    (fun y i j => Nat.find_min' bad ⟨i,j⟩)
  let F := active (6*B) \ active B
  have h : (F.card:ℝ) ≤ K*((6*B:ℕ):ℝ)^θ :=
    le_trans (by exact_mod_cast card_le_card ((sdiff_subset : F ⊆ active (6*B)).trans (active_dark _))) (p _ (by omega))
  have d : price s m ≤ K*((6*B:ℕ):ℝ)^θ * (B:ℝ)^(-s) := by
    refine low.trans ?_
    calc
      _ ≤ ∑ _r ∈ F, (B:ℝ)^(-s) := by
        apply sum_le_sum
        intro r hr
        obtain ⟨i,j⟩ := mem_sdiff.mp hr
        obtain ⟨_,nh,sh⟩ := am.mp i
        have f : B < r := lt_of_not_ge fun z => j (am.mpr ⟨z,nh,sh⟩)
        exact Real.rpow_le_rpow_of_nonpos br (by exact_mod_cast f.le) (by linarith)
      _ = (F.card:ℝ)*(B:ℝ)^(-s) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  have large : K*(6:ℝ)^θ / price s m < (B:ℝ)^(s-θ) := l B (by unfold B;omega)
  push_cast at d
  rw [Real.mul_rpow (by norm_num) br.le,←mul_assoc,mul_assoc,
    ←Real.rpow_add br,show θ + -s = -(s-θ) by ring,Real.rpow_neg br.le,
    ←div_eq_mul_inv,le_div_iff₀ (by positivity)] at d
  rw [div_lt_iff₀ vp] at large
  linarith


theorem isolation (h : ∀ x, Split x → PrimeReach x) (m : ℕ) :
    ¬PrimeReach m ↔ Root m ∧ ∀ q, ¬Shift m q := by
  constructor
  · intro n
    have l : 2 < m := lt_of_not_ge (mt baseGround (blocked n))
    refine ⟨⟨l,fun s => n (h _ s)⟩,fun q a => ?_⟩
    obtain ⟨_,k,b⟩ := am.mp (nonterminal n (shift_edge a) le_rfl)
    exact k (h _ b)
  rintro ⟨a,g⟩ v
  obtain ⟨B,i⟩ := reach_iff.mp v
  obtain ⟨q,hq,l,hp,_,_⟩ := overshoot i a.1 a.2
  exact g _ ⟨l,hq,by rwa [add_comm]⟩

theorem isolated_bridge (h : ∀ x, Split x → PrimeReach x) :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔
    ((∃ x, Root x) → ∃ m, Root m ∧ ∀ q, ¬Shift m q) := by
  rw [bridge]
  constructor
  · intro a e
    obtain ⟨m,_,u⟩ := a e
    exact ⟨m,(isolation h m).mp u⟩
  intro a e
  obtain ⟨m,k⟩ := a e
  refine ⟨m,⟨k.1,?_⟩,(isolation h m).mpr k⟩
  rintro ⟨r,_,j,_⟩
  exact k.2 _ (edge_shift k.1.1 j)

end Xinghan.TwinGate


