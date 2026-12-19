import FaceDifference

namespace Xinghan.FaceTransfer
open Finset Xinghan.FaceDifference
set_option maxHeartbeats 1100000

theorem moved_pair (c d x y t : ℝ) (cx : c ≥ 0) 
    (xBound : x ≤ c*(y+t)) (h : y ≤ d*t) : x ≤ (c*(d+1))*t := by
  calc
    _ ≤ c*(y+t) := xBound
    _ ≤ c*(d*t+t) := mul_le_mul_of_nonneg_left (by linarith) cx
    _ = _ := by ring

theorem step (I P L A V x d b e : ℝ) (d0 : 0 ≤ d) 
    (split : I ≤ P + L) (model : P ≤ d*A) (pivotBound : A ≤ x + V)
    (measure : x ≤ e) (ih : V ≤ b*L) :
    I ≤ d*e + (1+d*b)*L := by
  have h : A ≤ e+b*L := by linarith
  linarith [mul_le_mul_of_nonneg_left h d0]

theorem descent (U : Mask) (I : Mask → ℝ) (cost error : ℝ)
    (cp : 0 ≤ cost) (ep : 0 ≤ error)
    (lift : ∀ S : Mask, S ⊆ U → S.Nonempty →
      I S ≤ cost * (error + ∑ T ∈ S.powerset.filter (fun T => T.Nonempty ∧ T ≠ S), I T))
    (S : Mask) (hs : S ⊆ U) (ne : S.Nonempty) :
    I S ≤ ((1 + (2:ℝ)^U.card)*cost + 1)^S.card * error := by
  let R := (1 + (2:ℝ)^U.card)*cost+1
  have rp : 1 ≤ R := by dsimp [R]; nlinarith [show 0 ≤ (2:ℝ)^U.card*cost by positivity]
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let J := S.powerset.filter (fun T => T.Nonempty ∧ T ≠ S)
    let m := S.card-1
    have hm : S.card = m+1 := by
      have := card_pos.mpr ne
      dsimp [m]
      omega
    have hpow := one_le_pow₀ rp (n := m)
    have h1 : ∑ T ∈ J, I T ≤ ∑ _ ∈ J, R^m * error := by
      refine sum_le_sum fun T ht => ?_
      obtain ⟨ht',hn,hd⟩ := mem_filter.mp ht
      have s := mem_powerset.mp ht'
      have st : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨s,hd⟩
      have lt := card_lt_card st
      have tm : T.card ≤ m := by omega
      exact (ih T st (s.trans hs) hn).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ rp tm) ep)
    have hn : (J.card : ℝ) ≤ (2:ℝ)^U.card := by
      have sub : J ⊆ U.powerset := fun T ht =>
        mem_powerset.mpr ((mem_powerset.mp (mem_filter.mp ht).1).trans hs)
      have v := card_le_card sub
      rw [card_powerset] at v
      exact_mod_cast v
    rw [sum_const,nsmul_eq_mul] at h1
    have h2 : ∑ T ∈ J, I T ≤ (2:ℝ)^U.card * (R^m * error) :=
      h1.trans (mul_le_mul_of_nonneg_right hn
        (mul_nonneg (zero_le_one.trans hpow) ep))
    have e : error ≤ R^m * error := le_mul_of_one_le_left ep hpow
    have v : 0 ≤ R^m * error := ep.trans e
    calc
      I S ≤ cost * (error + ∑ T ∈ J, I T) := lift S hs ne
      _ ≤ cost * (R^m * error + 2^U.card * (R^m * error)) :=
        mul_le_mul_of_nonneg_left (add_le_add e h2) cp
      _ ≤ R^S.card*error := by
        rw [hm,pow_succ]
        dsimp only [R] at v ⊢
        linarith

theorem total (U : Mask) (I : Mask → ℝ) (cost error : ℝ)
    (cp : 0 ≤ cost) (ep : 0 ≤ error)
    (lift : ∀ S : Mask, S ⊆ U → S.Nonempty →
      I S ≤ cost * (error + ∑ T ∈ S.powerset.filter (fun T => T.Nonempty ∧ T ≠ S), I T))
    (h : 1 ≤ ∑ S ∈ U.powerset.filter Finset.Nonempty, I S) :
    1 ≤ 2^U.card * ((1 + (2:ℝ)^U.card)*cost + 1)^U.card * error := by
  let K := (1 + (2:ℝ)^U.card)*cost + 1
  have kp : 1 ≤ K := by dsimp [K]; nlinarith [show 0 ≤ (2:ℝ)^U.card*cost by positivity]
  have g : ∑ S ∈ U.powerset.filter Finset.Nonempty, I S ≤
      ∑ _ ∈ U.powerset.filter Finset.Nonempty, K^U.card * error := by
    refine sum_le_sum fun S hs => ?_
    obtain ⟨ht,n⟩ := mem_filter.mp hs
    have s := mem_powerset.mp ht
    exact (descent U I cost error cp ep lift S s n).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ kp (card_le_card s)) ep)
  rw [sum_const,nsmul_eq_mul] at g
  have r := card_filter_le U.powerset Finset.Nonempty
  rw [card_powerset] at r
  have v : ((U.powerset.filter Finset.Nonempty).card : ℝ) ≤ (2:ℝ)^U.card := by exact_mod_cast r
  rw [mul_assoc]
  exact (h.trans g).trans (mul_le_mul_of_nonneg_right v
    (mul_nonneg (pow_nonneg (zero_le_one.trans kp) _) ep))

end Xinghan.FaceTransfer

