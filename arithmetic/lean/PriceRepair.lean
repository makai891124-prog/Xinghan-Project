import Mathlib
namespace Xinghan.PriceRepair
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 1200000

def val (w : Finset α → ℝ) (s : Finset α) := ∑ d ∈ s.powerset, w d

/-- A point of the down-set survives only when all of its subpatterns survive. -/
def safe (ok : Finset α → Prop) (s : Finset α) : Prop := ∀ d ⊆ s, ok d

omit [DecidableEq α] in
theorem safe_sub {ok : Finset α → Prop} {s d : Finset α}
    (h : safe ok s) (hd : d ⊆ s) : safe ok d :=
  fun _ hu => h _ (hu.trans hd)

theorem difference (w : Finset α → ℝ) (s : Finset α) :
    ∑ u ∈ s.powerset, (-1:ℝ)^u.card * val w u = (-1:ℝ)^s.card * w s := by
  induction s using Finset.induction_on generalizing w with
  | empty => simp [val]
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha, ← sum_add_distrib, card_insert_of_notMem ha, pow_succ]
    let v : Finset α → ℝ := fun d => w (insert a d)
    have he (d : Finset α) (hd : d ∈ s.powerset) :
        (-1:ℝ)^d.card * val w d + (-1:ℝ)^(insert a d).card * val w (insert a d) =
        - ((-1:ℝ)^d.card * val v d) := by
      have hn : a ∉ d := fun h => ha (mem_powerset.mp hd h)
      have hv : val w (insert a d) = val w d + val v d := sum_powerset_insert hn w
      rw [hv,card_insert_of_notMem hn,pow_succ]
      ring
    rw [sum_congr rfl he, sum_neg_distrib, ih v]
    dsimp [v]
    ring

theorem coefficient_bound (w : Finset α → ℝ) (d : Finset α) :
    (w d)^2 ≤ (d.powerset.card:ℝ) * ∑ t ∈ d.powerset, (val w t)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq d.powerset
    (fun t => (-1:ℝ)^t.card) (val w)
  rw [difference, mul_pow] at h
  have hh (n : ℕ) : ((-1:ℝ)^n)^2 = 1 := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  simpa only [hh, sum_const, nsmul_eq_mul, mul_one, one_mul] using h

def cut (w : Finset α → ℝ) (ok : Finset α → Prop) [DecidablePred (safe ok)]
    (d : Finset α) : ℝ := if safe ok d then w d else 0

omit [DecidableEq α] in
theorem reads {w : Finset α → ℝ} {ok : Finset α → Prop} [DecidablePred (safe ok)]
    {s : Finset α} (hs : safe ok s) :
    val (cut w ok) s = val w s := by
  apply sum_congr rfl
  intro d hd
  simp only [cut,safe_sub hs (mem_powerset.mp hd),↓reduceIte]

theorem unsafe_cost (U : Finset (Finset α)) (p : Finset α → ℝ) (ok : Finset α → Prop)
    [DecidablePred ok] [DecidablePred (safe ok)] (C : ℝ)
    (down : ∀ s ∈ U, ∀ d ⊆ s, d ∈ U)
    (hp : ∀ s ∈ U, 0 ≤ p s)
    (he : ∀ d ∈ U, ∑ s ∈ U, (if d ⊆ s then p s else 0) ≤ C * p d) :
    (∑ s ∈ U, if safe ok s then 0 else p s) ≤
      C * (∑ d ∈ U, if ok d then 0 else p d) := by
  calc
    _ ≤ ∑ s ∈ U, ∑ d ∈ U, if ok d then 0 else if d ⊆ s then p s else 0 := by
      apply sum_le_sum
      intro s hs
      have hn : ∀ d ∈ U, 0 ≤ (if ok d then 0 else if d ⊆ s then p s else 0) :=
        fun d _ => by split_ifs <;> first | exact le_rfl | exact hp s hs
      by_cases h : safe ok s
      · simpa only [h, ↓reduceIte] using sum_nonneg hn
      simp only [h, ↓reduceIte]
      unfold safe at h
      push Not at h
      obtain ⟨d,hd,hf⟩ := h
      simpa only [hf,hd,↓reduceIte] using single_le_sum hn (down s hs d hd)
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      apply sum_le_sum
      intro d hd
      by_cases h : ok d
      · simp [h]
      · simpa only [h,↓reduceIte] using he d hd

end
end Xinghan.PriceRepair


