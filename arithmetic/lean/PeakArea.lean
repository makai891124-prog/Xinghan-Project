import PeakBill
namespace Xinghan.Absorb
open PrimeStep PeakDescent Orbit Finset
open scoped Classical
variable {B A m x r t : ℕ}

/-- Any member of the whole old component may supply the next high edge. -/
def Jump (x r : ℕ) : Prop := x < r ∧ ∃ y, Link x x y ∧ Fall r y
noncomputable def span (B x : ℕ) :=
  (Icc x B).filter fun b => ∀ r ≤ b, ¬Jump x r
noncomputable def part (B m : ℕ) := (dark B).filter (Link B m)

theorem reuse (h : GapLift.Lift x r) : Jump x r := by
  obtain ⟨a,y,d,e⟩ := h
  exact ⟨a,y,subpath le_rfl d,e⟩

theorem window (h : Jump x (x+t)) (B : ℕ) : (span B x).card ≤ t := by
  have sub : span B x ⊆ Ico x (x+t) := by
    intro b hb
    obtain ⟨i,f⟩ := mem_filter.mp hb
    exact mem_Ico.mpr ⟨(mem_Icc.mp i).1,lt_of_not_ge fun k => f _ k h⟩
  simpa using card_le_card sub

theorem resident (a : m ∈ keep B) :
    Icc m B ⊆ (part B m).biUnion (span B) := by
  intro b hb
  obtain ⟨i,j⟩ := mem_Icc.mp hb
  obtain ⟨k,l⟩ := mem_filter.mp a
  have hm := (mem_filter.mp k).2.1
  let F := (range (b+1)).filter (Link B m)
  have ne : F.Nonempty := ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),.stop⟩⟩
  obtain ⟨q,p⟩ := mem_filter.mp (max'_mem F ne)
  rw [mem_range] at q
  have g : ¬Ground (F.max' ne) := by
    intro h
    have := l 0 (p.trans (subpath (by omega) h))
    omega
  refine mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨dm.mpr ⟨by omega,g⟩,p⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,j⟩,?_⟩⟩
  rintro r hr ⟨h,y,d,e⟩
  have s : Link B m r := .up e (by omega) (p.trans (d.mono (by omega)))
  exact h.not_ge (le_max' F r (mem_filter.mpr ⟨mem_range.mpr (by omega),s⟩))

theorem separated (B : ℕ) :
    (↑(keep B) : Set ℕ).PairwiseDisjoint (part B) := by
  intro a ha b hb n
  apply disjoint_left.mpr
  intro x h k
  have t := (mem_filter.mp h).2.trans (mem_filter.mp k).2.symm
  exact n (le_antisymm ((mem_filter.mp ha).2 _ t) ((mem_filter.mp hb).2 _ t.symm))

/-- Sum over all *different* unresolved roots, without reusing a height payment. -/
theorem area (B : ℕ) :
    ∑ m ∈ keep B, (B+1-m) ≤ ∑ x ∈ dark B, (span B x).card := by
  calc
    _ ≤ ∑ m ∈ keep B, ∑ x ∈ part B m, (span B x).card := by
      apply sum_le_sum
      intro m h
      have z := (card_le_card (resident h)).trans card_biUnion_le
      rwa [Nat.card_Icc] at z
    _ = ∑ x ∈ (keep B).biUnion (part B), (span B x).card := (sum_biUnion (separated B)).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset
      intro x h
      obtain ⟨m,_,p⟩ := mem_biUnion.mp h
      exact (mem_filter.mp p).1

def Supply (β C : ℝ) :=
  ∀ x : ℕ, ¬Ground x → ∃ t, Jump x (x+t) ∧ (t:ℝ) ≤ C*(x:ℝ)^β
def Thin (θ K : ℝ) :=
  ∀ B : ℕ, 1 ≤ B → ((dark B).card:ℝ) ≤ K*(B:ℝ)^θ

theorem charge {β θ C K : ℝ} (s : Supply β C) (p : Thin θ K)
    (b : 0≤β) (c : 0<C) (B : ℕ) (j : 1 ≤ B) :
    ((∑ m ∈ keep B, (B+1-m) : ℕ):ℝ) ≤ (K*C)*(B:ℝ)^(θ+β) := by
  refine (show ((∑ m ∈ keep B, (B+1-m) : ℕ):ℝ) ≤
    ((∑ x ∈ dark B, (span B x).card : ℕ):ℝ) by exact_mod_cast area B).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _x ∈ dark B, C*(B:ℝ)^β := by
      apply sum_le_sum
      intro x hx
      obtain ⟨u,g⟩ := dm.mp hx
      obtain ⟨t,e,l⟩ := s _ g
      have d : ((span B x).card:ℝ) ≤ t := by exact_mod_cast window e B
      exact (d.trans l).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast u) b) c.le)
    _ = ((dark B).card:ℝ)*(C*(B:ℝ)^β) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (K*(B:ℝ)^θ)*(C*(B:ℝ)^β) := mul_le_mul_of_nonneg_right (p _ j) (by positivity)
    _ = _ := by
      rw [Real.rpow_add (by exact_mod_cast (show 0 < B by omega) : (0:ℝ)<B)]
      ring

theorem reached {β θ C K : ℝ} (s : Supply β C) (p : Thin θ K)
    (b : 0≤β) (c : 0<C) (h : θ+β < 1) : ∀ x, PrimeReach x := by
  apply full.mpr
  intro m a
  obtain ⟨B,j,v⟩ := GapLift.choose_height (D:=K*C) h m
  have g := charge s p b c B j
  have u : m ≤ B := by
    have hk : 0 ≤ K := by simpa using (show (0:ℝ) ≤ K*((1:ℕ):ℝ)^θ by
      exact le_trans (by positivity : (0:ℝ) ≤ (dark 1).card) (p 1 le_rfl))
    exact_mod_cast (le_trans (le_add_of_nonneg_right (by positivity)) v)
  have hm : m ∈ keep B := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),a.1⟩,(forever.mp a).2 B⟩
  have e : B+1-m ≤ ∑ z ∈ keep B, (B+1-z) :=
    single_le_sum (f:=fun z : ℕ => B+1-z) (fun _ _ => Nat.zero_le _) hm
  have z : (B:ℝ)+1 ≤ (m:ℝ)+((∑ z ∈ keep B, (B+1-z) : ℕ):ℝ) := by
    exact_mod_cast (show B+1 ≤ m+∑ z ∈ keep B, (B+1-z) by omega)
  linarith

end Xinghan.Absorb

