import PriceRepair
import FibreKernel
import RecoveryBound

namespace Xinghan.ClipAdjoint
open Finset Xinghan.FibreKernel
variable {α : Type*} [DecidableEq α]
noncomputable section
set_option maxHeartbeats 1200000

def moment (U : Finset α) (y : Finset α → ℝ) (d : Finset α) :=
  ∑ s ∈ U.powerset, y s * hit d s

def dual (U : Finset α) (B : Finset (Finset α)) (y : Finset α → ℝ) (s : Finset α) :=
  ∑ t ∈ B, ((-1:ℝ)^t.card * moment U y t) * ((-1:ℝ)^s.card * hit s t)

theorem outside (U : Finset α) (B : Finset (Finset α)) (y : Finset α → ℝ)
    (hl : ∀ t ∈ B, t.powerset ⊆ B) (s : Finset α) (h : s ∉ B) :
    dual U B y s = 0 := by
  apply sum_eq_zero
  intro t ht
  have hn : ¬ s ⊆ t := fun a => h (hl t ht (mem_powerset.mpr a))
  simp [hit,hn]

theorem difference_hit (t d : Finset α) :
    ∑ s ∈ t.powerset, (-1:ℝ)^s.card * hit d s =
      (-1:ℝ)^t.card * (if t=d then 1 else 0) := by
  let w (r : Finset α) : ℝ := if r=d then 1 else 0
  have hv (s : Finset α) : PriceRepair.val w s = hit d s := by
    simp [PriceRepair.val,w,hit]
  simpa only [hv,w] using PriceRepair.difference w t

theorem cut_moment (U : Finset α) (B : Finset (Finset α)) (y : Finset α → ℝ)
    (hB : B ⊆ U.powerset) (d : Finset α) :
    moment U (dual U B y) d = if d ∈ B then moment U y d else 0 := by
  unfold moment dual
  simp only [sum_mul]
  rw [sum_comm]
  have hterm (t : Finset α) (ht : t ∈ B) :
      ∑ s ∈ U.powerset,
        (-1:ℝ)^t.card * moment U y t * ((-1:ℝ)^s.card * hit s t) * hit d s =
      if t=d then moment U y t else 0 := by
    have e : U.powerset.filter (· ⊆ t) = t.powerset := by
      ext s
      simp only [mem_filter,mem_powerset]
      exact and_iff_right_of_imp (fun a => a.trans (mem_powerset.mp (hB ht)))
    have r : (∑ s ∈ U.powerset, (-1:ℝ)^t.card * moment U y t *
          ((-1:ℝ)^s.card * hit s t) * hit d s) =
        (-1:ℝ)^t.card * moment U y t * ∑ s ∈ t.powerset, (-1:ℝ)^s.card * hit d s := by
      rw [← e,sum_filter,mul_sum]
      apply sum_congr rfl
      intro s _
      by_cases a : s ⊆ t <;> simp [a,hit,mul_assoc]
    rw [r, difference_hit]
    have sq : ((-1:ℝ)^t.card)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];norm_num
    split_ifs <;> nlinarith [congrArg (fun x : ℝ => x * moment U y t) sq]
  change (∑ t ∈ B, ∑ s ∈ U.powerset, (-1:ℝ)^t.card * moment U y t *
        ((-1:ℝ)^s.card * hit s t) * hit d s) = _
  rw [sum_congr rfl hterm]
  simp [moment]

theorem preserves_empty (U : Finset α) (B D : Finset (Finset α)) (h : α → ℝ)
    (hB : B ⊆ U.powerset) (he : ∅ ∈ B) (hD : D ⊆ U.powerset)
    (cl : ∀ d ∈ D, d.powerset ⊆ D) (h0 : ∅ ∈ D) (w : Finset α → ℝ) :
    ∑ s ∈ U.powerset,
      dual U B (fun t => mass h t * K U h D t) s * (∑ d ∈ D, w d * hit d s) =
      w ∅ * total U h := by
  let y (s : Finset α) := mass h s * K U h D s
  have hh (d : Finset α) (hd : d ∈ D) :
      moment U (dual U B y) d = if d = ∅ then total U h else 0 := by
    rw [cut_moment U B y hB]
    have hm : moment U y d = if d = ∅ then total U h else 0 := by
      simpa [moment,y,mul_assoc] using reads_hit U h D hD hd (cl d hd)
    rw [hm]
    by_cases a : d = ∅ <;> simp [a,he]
  change ∑ s ∈ U.powerset, dual U B y s * (∑ d ∈ D, w d * hit d s) = _
  simp only [mul_sum]
  rw [sum_comm]
  have hv (d : Finset α) (hd : d ∈ D) :
      ∑ s ∈ U.powerset, dual U B y s * (w d * hit d s) =
      w d * (if d = ∅ then total U h else 0) := by
    rw [← hh d hd]
    unfold moment
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl hv]
  simp [h0]
end
end Xinghan.ClipAdjoint
