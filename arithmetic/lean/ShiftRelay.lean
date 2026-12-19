import WaitPower

namespace Xinghan.GapLift
open PrimeStep PeakDescent Orbit CutRange Finset
open scoped Classical

variable {m t B x y r p q : ℕ} {β θ C : ℝ}

/-- The higher vertex need only have an incoming edge into any descendant of x. -/
def Lift (x r : ℕ) : Prop := x < r ∧ ∃ y, Drain x y ∧ Fall r y

theorem direct (h : Shift x q) : Lift x (x+q) :=
  ⟨by have := h.1; omega,x,.stop _,shift_edge h⟩

theorem terminal (hx : 2 < x) (hs : ¬Split x) :
    Lift x (x+q) ↔ Shift x q := by
  refine ⟨?_,direct⟩
  rintro ⟨_,y,d,e⟩
  cases d with
  | stop => simpa using edge_shift hx e
  | cons f _ => exact (hs ((split_iff hx).mpr ⟨_,f⟩)).elim

theorem price (hx : 2 < x) :
    Lift x (x+t) ↔ 0 < t ∧ ∃ y, Drain x y ∧ y ≤ x ∧
       3 ≤ x-y+t ∧ (x-y+t).Prime ∧ (x+y+t).Prime := by
  constructor
  · rintro ⟨u,y,d,e⟩
    have l : y ≤ x := by
      clear u e hx
      induction d with
      | stop => exact le_rfl
      | cons f _ ih => exact ih.trans f.lt.le
    obtain ⟨h,k,a⟩ := e.form (by omega)
    exact ⟨by omega,y,d,l,by omega,
      by rwa [show x-y+t=x+t-y by omega],
      by rwa [show x+y+t=x+t+y by omega]⟩
  rintro ⟨u,y,d,l,a,k,h⟩
  refine ⟨by omega,y,d,(ray_iff (by omega : 2<x+t)).mp ?_⟩
  exact ⟨by omega,by rwa [show x+t+y=x+y+t by omega],by rwa [show x+t-y=x-y+t by omega]⟩

/-- Reusing a genuine split by translating both primes. -/
theorem translate (hx : 2 < x) (hp : p.Prime) (hq : q.Prime) (l : q ≤ p)
    (a : p+q=2*x) (ht : 0<t) (f : (p+t).Prime) (g : (q+t).Prime) :
    Lift x (x+t) := by
  have o := hp.eq_two_or_odd
  have o' := hq.eq_two_or_odd
  have := hq.two_le
  have e : Fall x ((p-q)/2) := by
    convert Fall.pair p q hp hq l (by omega) (by omega) using 1
    omega
  exact (price hx).mpr ⟨ht,_,.cons e (.stop _),e.lt.le,by omega,
    by rwa [show x-(p-q)/2+t=q+t by omega],by rwa [show x+(p-q)/2+t=p+t by omega]⟩

theorem Lift.use (h : Lift x r) (e : Cap B r) : Cap B x := by
  obtain ⟨j,_,d,f⟩ := h
  exact d.backward (j.le.trans e.le) (.down f e.le e)

/-- Any family of *specified* inexpensive paths is enough for the comparison. -/
noncomputable def unpaid (B : ℕ) :=
  (range (B+1)).filter (fun x => ¬Cap B x)

noncomputable def lag (B x : ℕ) :=
  (Icc x B).filter (fun b => ∀ r ≤ b, ¬Lift x r)

theorem lag_bound (f : Lift x r) (B : ℕ) : (lag B x).card ≤ r-x := by
  have h : lag B x ⊆ Ico x r := by
    intro b hb
    obtain ⟨i,j⟩ := mem_filter.mp hb
    exact mem_Ico.mpr ⟨(mem_Icc.mp i).1,lt_of_not_ge fun k => j _ k f⟩
  simpa using card_le_card h

theorem unpaid_dark : unpaid B ⊆ dark B := by
  intro a ha
  obtain ⟨i,j⟩ := mem_filter.mp ha
  have h : a ≤ B := Nat.le_of_lt_succ (mem_range.mp i)
  exact dm.mpr ⟨h,fun g => j (g.cap h)⟩

theorem lag_cover (h : ¬Cap B m) :
    Icc m B ⊆ (unpaid B).biUnion (lag B) := by
  intro b hb
  obtain ⟨l,u⟩ := mem_Icc.mp hb
  let A := (range (b+1)).filter fun x => ¬Cap B x
  have pos : A.Nonempty := ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩⟩
  obtain ⟨j,d⟩ := mem_filter.mp (max'_mem A pos)
  rw [mem_range] at j
  refine mem_biUnion.mpr ⟨A.max' pos,mem_filter.mpr ⟨mem_range.mpr (by omega),d⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,u⟩,?_⟩⟩
  intro r hr f
  have hr' : r ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega),fun c => d (f.use c)⟩
  exact f.1.not_ge (le_max' A r hr')

theorem lag_lower (h : ¬Cap B m) : B+1-m ≤ ∑ x ∈ unpaid B, (lag B x).card := by
  have a := (card_le_card (lag_cover h)).trans card_biUnion_le
  rwa [Nat.card_Icc] at a

theorem witness (h : ¬Cap B m) (t : (scans B).card*q < B+1-m) :
    ∃ x ∈ unpaid B, ∀ j ≤ q, ¬Lift x (x+j) := by
  by_contra! n
  refine t.not_ge ((lag_lower h).trans ?_)
  calc
    _ ≤ ∑ _x ∈ unpaid B, q := by
      apply sum_le_sum
      intro x hx
      obtain ⟨j,hj,f⟩ := n x hx
      simpa using (lag_bound f B).trans (show x+j-x ≤ q by omega)
    _ = (unpaid B).card*q := by simp
    _ ≤ _ := Nat.mul_le_mul_right q (card_le_card (unpaid_dark.trans (dark_sub _)))

def Relay (β C : ℝ) : Prop :=
  ∀ x : ℕ, ¬Ground x → ∃ t, Lift x (x+t) ∧ (t:ℝ) ≤ C*(x:ℝ)^β

theorem relay_budget (p : ∀ k, Plenty k) (f : FewBound) (ht : 83/641 < θ)
    (h : Relay β C) (hc : 0 < C) (hb : 0 ≤ β) :
    ∃ D : ℝ, 0 < D ∧ ∀ B : ℕ, 1 ≤ B → ∀ m : ℕ,
      (m:ℝ) + D*(B:ℝ)^(θ+β) ≤ B → Cap B m := by
  obtain ⟨K,hk,hg⟩ := cumulative (seed_plenty p) f ht
  refine ⟨K*C,by positivity,fun B hx m hB => ?_⟩
  by_contra hn
  have a : (B:ℝ)+1 ≤ (m:ℝ)+((∑ x ∈ unpaid B, (lag B x).card : ℕ):ℝ) := by
    exact_mod_cast (show B+1 ≤ m+∑ x ∈ unpaid B, (lag B x).card by have := lag_lower hn;omega)
  have z : ((∑ x ∈ unpaid B, (lag B x).card : ℕ):ℝ) ≤ (K*C)*(B:ℝ)^(θ+β) := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _x ∈ unpaid B, C*(B:ℝ)^β := by
        apply sum_le_sum
        intro x hx
        obtain ⟨u,g⟩ := dm.mp (unpaid_dark hx)
        obtain ⟨t,e,b⟩ := h x g
        have d : ((lag B x).card:ℝ) ≤ (t:ℝ) := by
          exact_mod_cast (lag_bound e B).trans (show x+t-x ≤ t by omega)
        exact (d.trans b).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast u) hb) hc.le)
      _ = ((unpaid B).card:ℝ)*(C*(B:ℝ)^β) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (K*(B:ℝ)^θ)*(C*(B:ℝ)^β) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (by exact_mod_cast card_le_card (unpaid_dark.trans (dark_sub B))) (hg B hx)
      _ = _ := by
        rw [Real.rpow_add (by exact_mod_cast (show 0 < B by omega) : (0:ℝ)<B)]
        ring
  linarith

theorem relay_full (p : ∀ k, Plenty k) (f : FewBound)
    (h : Relay β C) (hc : 0 < C) (hb : 0 ≤ β) (hu : β < 558/641) :
    ∀ x, PrimeReach x := by
  let θ : ℝ := ((83/641)+(1-β))/2
  have ht : 83/641 < θ := by unfold θ;linarith
  have hlt : θ+β < 1 := by unfold θ;linarith
  obtain ⟨D,_,hd⟩ := relay_budget p f ht h hc hb
  intro x
  obtain ⟨B,hB,hm⟩ := choose_height (D:=D) hlt x
  exact (hd B hB x hm).ambient

end Xinghan.GapLift

