import Mathlib
namespace Xinghan.ReuseChain
open Finset
set_option maxHeartbeats 1600000

def one (a b d : ℚ) := a+b+d-1
def tri (a b c d e f : ℚ) := a+b+c+d+e+f-2
def rem (a b c d e f : ℚ) := tri a b c d e f - one a b d - one a c e

theorem difference (a b c d e f : ℚ) : rem a b c d e f = f-a := by
  unfold rem tri one
  ring

def elim (a a' b c aa ab a'b ac a'c bc : ℚ) :=
  one a a' aa + (tri a b c ab ac bc - one a c ac) +
    (tri a' b c a'b a'c bc - one a' c a'c) - tri a a' b aa ab a'b

theorem eliminate (a a' b c aa ab a'b ac a'c bc : ℚ) :
    elim a a' b c aa ab a'b ac a'c bc = b-1+2*bc := by
  unfold elim tri one
  ring

theorem endcap (a a' b t u c v aa ab a'b at' a't au a'u ac a'c bc tc uc bt bu tu vb vt vu vc : ℚ) :
    tri b t u bt bu tu -
    (elim a a' b c aa ab a'b ac a'c bc + elim a a' t c aa at' a't ac a'c tc +
      elim a a' u c aa au a'u ac a'c uc) +
    2*(rem v b c vb vc bc + rem v t c vt vc tc + rem v u c vu vc uc) -
    (rem v b t vb vt bt + rem v b u vb vu bu + rem v t u vt vu tu) = 1-3*v := by
  simp only [eliminate, difference, tri]
  ring

theorem one_step (j i : ℕ) (F : ℕ → ℚ) (Y Z T U B : ℕ → ℕ → ℚ)
    (ht : ∀ k < j, T i k = B i k - F i + Y i k + Z i (i+k))
    (hu : ∀ k < j, U i k = B i k - F (i+1) + Y (i+1) k + Z (i+1) (i+k)) :
    ∑ k ∈ range j, (T i k - U i k) =
      ((j:ℚ) * F (i+1) - ∑ k ∈ range j, (Y (i+1) k + Z (i+1) (i+1+k))) -
      ((j:ℚ) * F i - ∑ k ∈ range j, (Y i k + Z i (i+k))) +
      (Z (i+1) (i+j) - Z (i+1) i) := by
  have hz : ∑ k ∈ range j, (Z (i+1) (i+1+k) - Z (i+1) (i+k)) =
      Z (i+1) (i+j) - Z (i+1) i := by
    simpa only [Nat.add_zero, show ∀ k : ℕ, i+1+k = i+(k+1) by intro k; omega] using
      sum_range_sub (fun k => Z (i+1) (i+k)) j
  rw [← hz]
  have hf : (j:ℚ)*F (i+1) = ∑ _k ∈ range j, F (i+1) := by simp
  have hg : (j:ℚ)*F i = ∑ _k ∈ range j, F i := by simp
  rw [hf, hg, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [ht k (mem_range.mp hk), hu k (mem_range.mp hk)]
  ring

theorem cancellation (j m : ℕ) (F : ℕ → ℚ) (Y Z T U B : ℕ → ℕ → ℚ)
    (ht : ∀ i < m, ∀ k < j, T i k = B i k - F i + Y i k + Z i (i+k))
    (hu : ∀ i < m, ∀ k < j, U i k = B i k - F (i+1) + Y (i+1) k + Z (i+1) (i+k)) :
    (∑ i ∈ range m, ∑ k ∈ range j, (T i k - U i k)) -
      (∑ i ∈ range m, (Z (i+1) (i+j) - Z (i+1) i)) +
      (∑ k ∈ range j, (Y m k + Z m (m+k))) -
      (∑ k ∈ range j, (Y 0 k + Z 0 k)) = (j:ℚ) * (F m - F 0) := by
  let V (i : ℕ) := (j:ℚ) * F i - ∑ k ∈ range j, (Y i k + Z i (i+k))
  have h : (∑ i ∈ range m, ∑ k ∈ range j, (T i k - U i k)) -
      (∑ i ∈ range m, (Z (i+1) (i+j) - Z (i+1) i)) = V m - V 0 := by
    rw [← sum_range_sub V m, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [one_step j i F Y Z T U B (ht i (mem_range.mp hi)) (hu i (mem_range.mp hi))]
    exact add_sub_cancel_right _ _
  rw [h]
  simp only [V, Nat.zero_add]
  ring

theorem transition {t e r y : ℚ} (he : 0 < e) (hr : 2 ≤ r)
    (ht : (r+4)*e ≤ t) (hy : e ≤ y) (hy' : y ≤ (r+1)*e) :
    let l := (1-1/r)*e
    let z := t+e/(2*r)-y
    0 < -t+y+z ∧ -(t-l)+y+z < e ∧ 0 < l ∧ 0 < z ∧ y < t-l ∧ z < t-l := by
  dsimp
  have h0 : 0 < r := by linarith
  have hu : 0 < e/(2*r) := by positivity
  have hp : (1-1/r)*e = e - 2*(e/(2*r)) := by field_simp
  have hv : 2*(e/(2*r)) < e := by
    field_simp
    nlinarith
  rw [hp]
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Xinghan.ReuseChain

