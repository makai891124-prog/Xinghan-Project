import Mathlib
namespace Xinghan.TwoEnds
open Finset
set_option maxHeartbeats 900000

/-- At q <= r the fraction paid by selecting r. -/
def switched (q r : Bool) : ℚ :=
  if q then if r then 1/2 else 1 else 0

/-- The direction read by the parent at y, selecting v.
The exponent complementary to v belongs to the chosen band. -/
def face (y v : Bool) : ℚ := if y then if v then 1/2 else 1 else 0

theorem split (y v : Bool) : face y v + face v y = if y || v then 1 else 0 := by
  cases y <;> cases v <;> norm_num [face]

theorem allowed (q r : Bool) : 0 ≤ switched q r ∧ switched q r ≤ 1 := by
  cases q <;> cases r <;> norm_num [switched]

theorem accounting (q r : Bool) (a b : ℚ) :
    (1-switched q r)*a + switched q r*b =
      a + (if q then b-a else 0) - (if q && r then (b-a)/2 else 0) := by
  cases q <;> cases r <;> norm_num [switched]; ring

theorem reads_large (inBand : Bool) :
    switched true inBand = face true inBand := by rfl

theorem reads_small (inBand : Bool) :
    1 - switched inBand true = face true inBand := by
  cases inBand <;> norm_num [switched,face]

theorem no_duplication {ι : Type*} (s : Finset ι) (q r : ι → Bool) (wt : ι → ℚ) :
    (∑ i ∈ s, face (q i) (r i)*wt i) + (∑ i ∈ s, face (r i) (q i)*wt i) =
       ∑ i ∈ s.filter (fun i => q i || r i), wt i := by
  rw [← sum_add_distrib,sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [← add_mul,split]
  split_ifs <;> simp

theorem payment {ι : Type*} (s : Finset ι) (q r : ι → Bool) (wt : ι → ℚ)
    (L R F G err : ℚ)
    (lo : L ≤ F + ∑ i ∈ s.filter (fun i => q i || r i), wt i)
    (hi : (∑ i ∈ s, face (q i) (r i)*wt i) + (∑ i ∈ s, face (r i) (q i)*wt i)
      ≤ R + G + err) :
    L - F - R - G ≤ err := by
  rw [no_duplication] at hi
  linarith

theorem forced_pair {f g : ℝ} (hf : |f| ≤ 1/100) (hg : |g| ≤ 1/100) :
    49/50 ≤ |f+g-1| := by
  rw [abs_le] at hf hg
  linarith [neg_le_abs (f+g-1)]

theorem forced_triple {x a b xa xb ab : ℝ} (hx : |x| ≤ 1/100) (ha : |a| ≤ 1/100)
    (hb : |b| ≤ 1/100) (hu : |xa| ≤ 1/5) (hv : |xb| ≤ 1/5) (hw : |ab| ≤ 1/100) :
    14/25 ≤ 1+xa+xb+ab-x-a-b := by
  rw [abs_le] at hx ha hb hu hv hw
  linarith

theorem read_back {x X y c r τ a b : ℝ}
    (_hx : 32118/100000 ≤ X) (hh : X ≤ x) (ht : x ≤ 33331/100000)
    (hy : 50005/100000-X ≤ y ∧ y ≤ 241/1000)
    (hc : 50005/100000-X ≤ c ∧ c ≤ 241/1000)
    (hn : 0 ≤ τ ∧ τ ≤ 1/1000000) (he : x+y+c+r+τ=1)
    (ha : c-36/1000+6/1000000 ≤ 3*a)
    (hb : c-36/1000+6/1000000 ≤ 3*b) :
    (1-x-y)/3 < r ∧ r < 2*(1-x-y)/3 ∧ r < 1/3 ∧
      (1-x-y-r-36/1000)/3 < a ∧ (1-x-y-r-36/1000)/3 < b := by
  rcases hy with ⟨_,_⟩
  rcases hc with ⟨_,_⟩
  rcases hn with ⟨_,_⟩
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem reflection_step {u q a f e : ℝ} (hp : e ≤ u)
    (hs : -(e-1/1000000) < q) (ha : |a| ≤ 1/10000000)
    (he : f=u+q-a) : 8/10000000 < f := by
  rw [abs_le] at ha
  linarith

theorem reflection_overlap {old new l r U V dist : ℝ} (h : new ≤ l+r+old-U-V)
    (hu : l-18101/1000000 ≤ U) (hv : r-18101/1000000 ≤ V)
    (hn : old = dist - 2*(18125/1000000)) :
    new ≤ dist-45/1000000 := by linarith

end Xinghan.TwoEnds

