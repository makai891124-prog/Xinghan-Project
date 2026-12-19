import OrbitCore
import CutRange
namespace Xinghan.Orbit
open PrimeStep PeakDescent CutRange Finset Filter
open scoped Classical

def pairs (n : ℕ) := ((Icc 1 n).filter (fun p => p.Prime ∧ (n-p).Prime)).card

noncomputable def margin (n : ℕ) : ℝ :=
  (1/768000 : ℝ) * (n:ℝ) / Real.log n ^ 2

noncomputable def few (X : ℕ) :=
  (Icc X (2*X)).filter (fun n => Even n ∧ (pairs n : ℝ) < margin n)

/-- The exact external low multiplicity estimate (ordered prime pairs). -/
def FewBound : Prop := ∀ θ : ℝ, (83/641 : ℝ) < θ →
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((few X).card : ℝ) ≤ C * (X:ℝ)^θ

/-- D6 exceptional estimate required only at this much coarser precision. -/
def Seed : Prop := ∀ᶠ m : ℕ in atTop,
  2 * (((range m).filter fun n => ¬Route 6 n).card : ℝ) < margin (2*m)

noncomputable def Scan (m : ℕ) : Prop := (children m).card ≤ (dark (m-1)).card
noncomputable def scans (B : ℕ) := (range (B+1)).filter Scan
variable {m B : ℕ}

theorem pc (hm : 2 < m) : pairs (2*m) ≤ 2 * (children m).card := by
  let L := (children m).image (fun y => m-y)
  let R := (children m).image (fun y => m+y)
  have h : ((Icc 1 (2*m)).filter (fun p => p.Prime ∧ (2*m-p).Prime)) ⊆ L ∪ R := by
    intro p hp
    obtain ⟨hp',h₁,h₂⟩ := mem_filter.mp hp
    have h₂' := mem_Icc.mp hp'
    have ha := h₁.two_le
    have hb := h₂.two_le
    have op := h₁.eq_two_or_odd
    have oq := h₂.eq_two_or_odd
    rw [mem_union]
    by_cases h : p ≤ m
    · left
      refine mem_image.mpr ⟨m-p,cm.mpr ((ray_iff hm).mp ?_),by omega⟩
      exact ⟨by omega,by rwa [show m+(m-p)=2*m-p by omega],by rwa [show m-(m-p)=p by omega]⟩
    right
    refine mem_image.mpr ⟨p-m,cm.mpr ((ray_iff hm).mp ?_),by omega⟩
    exact ⟨by omega,by rwa [show m+(p-m)=p by omega],by rwa [show m-(p-m)=2*m-p by omega]⟩
  rw [two_mul (children m).card]
  exact (card_le_card h).trans ((card_union_le L R).trans (Nat.add_le_add card_image_le card_image_le))

theorem scanned {x : ℕ} (h : ¬Ground x) : Scan x := card_le_card (below h)

theorem dark_sub (B : ℕ) : dark B ⊆ scans B := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := dm.mp hx
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),scanned h₂⟩

theorem bad_scan (seed : Seed) : ∀ᶠ x : ℕ in atTop, Scan x → (pairs (2*x) : ℝ) < margin (2*x) := by
  filter_upwards [seed,eventually_ge_atTop 3] with x h h₃ hsc
  have hsub : dark (x-1) ⊆ (range x).filter fun n => ¬ Route 6 n := by
    intro y hy
    obtain ⟨hy',hng⟩ := dm.mp hy
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), fun hr => hng hr.ground⟩
  have ht := (pc (show 2 < x by omega)).trans
    (Nat.mul_le_mul_left 2 ((show (children x).card ≤ _ from hsc).trans (card_le_card hsub)))
  exact lt_of_le_of_lt (by exact_mod_cast ht) h

theorem halfstep (seed : Seed) :
    ∀ᶠ B : ℕ in atTop, (scans B).card ≤ (scans (B/2)).card + (few B).card := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (bad_scan seed)
  filter_upwards [eventually_ge_atTop (2*n)] with B hB
  let T := (scans B).filter (fun x => B/2 < x)
  have h : T.image (fun x => 2*x) ⊆ few B := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    obtain ⟨hxs,hu⟩ := mem_filter.mp hx
    obtain ⟨hxl,hs⟩ := mem_filter.mp hxs
    rw [mem_range] at hxl
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,even_two_mul _,hn x (by omega) hs⟩
  have hj : Set.InjOn (fun x : ℕ => 2*x) T := by
    intro x _ y _ hh
    dsimp at hh
    omega
  have ht := card_le_card h
  rw [card_image_of_injOn hj] at ht
  have hu : scans B ⊆ scans (B/2) ∪ T := by
    intro x hx
    rw [mem_union]
    rcases le_or_gt x (B/2) with u|u
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp hx).2⟩)
    exact Or.inr (mem_filter.mpr ⟨hx,u⟩)
  exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_left ht _))

theorem cumulative (seed : Seed) (ext : FewBound) {θ : ℝ} (hθ : (83/641:ℝ) < θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X → ((scans X).card : ℝ) ≤ K * (X:ℝ)^θ := by
  have ht : 0 < θ := by linarith
  obtain ⟨C,hC,hg⟩ := ext θ hθ
  obtain ⟨N,hN⟩ := eventually_atTop.1 (halfstep seed)
  let a := (1/2:ℝ)^θ
  have ha : a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ht
  let K := max ((N:ℝ)+4) (C/(1-a))
  have hk : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hkc : K*a+C ≤ K := by
    have z := (div_le_iff₀ (sub_pos.mpr ha)).mp (show C/(1-a) ≤ K from le_max_right _ _)
    linarith
  refine ⟨K,hk,?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    intro hx
    have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
    by_cases hu : X < max N 3
    · have hcard : (scans X).card ≤ N+4 :=
        (card_le_card (filter_subset _ _)).trans (by rw [card_range];omega)
      have hk' : ((scans X).card : ℝ) ≤ (N:ℝ)+4 := by exact_mod_cast hcard
      exact (hk'.trans (le_max_left _ _)).trans
        (le_mul_of_one_le_right hk.le (Real.one_le_rpow hx' ht.le))
    have hhs : ((scans X).card : ℝ) ≤ ((scans (X/2)).card : ℝ) + (few X).card :=
      by exact_mod_cast hN X (by omega)
    have hr : ((X/2:ℕ):ℝ)^θ ≤ a * (X:ℝ)^θ := by
      unfold a
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      apply Real.rpow_le_rpow (by positivity) _ ht.le
      have hz : (2:ℝ)*((X/2:ℕ):ℝ) ≤ X := by exact_mod_cast Nat.mul_div_le X 2
      linarith
    have hrec := (ih (X/2) (by omega) (by omega)).trans (mul_le_mul_of_nonneg_left hr hk.le)
    refine hhs.trans ((add_le_add hrec (hg X (by omega))).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hkc (by positivity : 0 ≤ (X:ℝ)^θ)]

theorem every_cut (seed : Seed) (ext : FewBound) {θ : ℝ} (hθ : (83/641:ℝ) < θ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X → ∀ (r : ℕ) (S : Finset ℕ), Cut r S →
      ((S ∩ range (X+1)).card : ℝ) ≤ K * (X:ℝ)^θ := by
  obtain ⟨K,hk,u⟩ := cumulative seed ext hθ
  refine ⟨K,hk,fun X hX r S c => ?_⟩
  have inc : S ∩ range (X+1) ⊆ dark X := by
    intro z hz
    obtain ⟨a,b⟩ := mem_inter.mp hz
    exact dm.mpr ⟨by rw [mem_range] at b; omega,(dm.mp (all_cuts c a)).2⟩
  exact le_trans (by exact_mod_cast card_le_card (inc.trans (dark_sub X))) (u X hX)

end Xinghan.Orbit
