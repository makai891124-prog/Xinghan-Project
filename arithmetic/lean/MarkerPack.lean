import Marker

namespace Xinghan.Marker
open Parity Finset

def demand (D : Design) (g : Pattern → ℚ) : ℚ :=
  g D.base + (∑ q ∈ D.base, g {q}) +
    ∑ B ∈ D.sets, ∑ X ∈ B.powerset, g (insert (D.mark B) X)

theorem fee (D : Design) : demand D 1 = 1 + (D.base.card:ℚ) +
    ∑ B ∈ D.sets, (2:ℚ)^B.card := by
  simp [demand]

theorem demand_add (D : Design) (g : Pattern → ℚ) (v : ℚ) :
    demand D (fun A => g A + v) = demand D g + v * demand D 1 := by
  unfold demand
  simp only [Pi.one_apply,sum_add_distrib,mul_add,mul_sum,mul_one]
  ring

theorem estimate (D : Design) (f : Pattern → ℚ) (u : ℚ) :
    2*u*contrast D f ≤ demand D (fun A => (f A)^2) + u^2 * demand D 1 := by
  rw [← demand_add,contrast_apply,demand,mul_sub,mul_sub]
  rw [sub_eq_add_neg,sub_eq_add_neg,mul_sum,mul_sum,← sum_neg_distrib,← sum_neg_distrib]
  refine add_le_add (add_le_add ?_ (sum_le_sum fun q _ => ?_)) (sum_le_sum fun B _ => ?_)
  · nlinarith only [sq_nonneg (f D.base-u)]
  · nlinarith only [sq_nonneg (f {q}+u)]
  · rw [shifted_apply,← mul_assoc,mul_sum,← sum_neg_distrib]
    refine sum_le_sum fun X _ => ?_
    rcases neg_one_pow_eq_or (R:=ℚ) B.card with h|h <;>
      rcases neg_one_pow_eq_or (R:=ℚ) X.card with k|k <;>
        rw [h,k] <;> nlinarith only [sq_nonneg (f (insert (D.mark B) X)+u),
          sq_nonneg (f (insert (D.mark B) X)-u)]

variable {ι : Type} (N j : ℕ) (I : Finset ι) (D : ι → Design)

/-- Each occurrence consumes one row of its exact label. -/
def Enough : Prop :=
  ∀ g : Pattern → ℚ, (∀ A, 0 ≤ g A) →
    (∑ i ∈ I, demand (D i) g) ≤ ∑ p ∈ activeRows N j, g (lab N p)

def spend := ∑ i ∈ I, demand (D i) 1
def signal := ∑ i ∈ I, (((D i).base.card : ℚ) - 1)

theorem global_estimate (fit : ∀ i ∈ I, Fits (D i) (cheap N (activeRows N j)))
    (cap : Enough N j I D) (w : ℕ →₀ ℚ) (hw : allowed N w) (s : ℚ) :
    2*s*signal I D ≤ energy N (activeRows N j) w + s^2 * spend I D := by
  let G := cheap N (activeRows N j)
  obtain ⟨c,hc⟩ := compressRows N _ (activeNZ N j) w hw
  let f := response G c
  have eq : (∑ p ∈ activeRows N j, (f (lab N p))^2) = energy N (activeRows N j) w := by
    refine sum_congr rfl fun p hp => ?_
    simp only [f,response,G,Pi.sub_apply,Pi.one_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,lab,hc p hp]
  have bound := (cap (fun A => (f A)^2) (fun _ => sq_nonneg _)).trans_eq eq
  calc
    _ ≤ ∑ i ∈ I, (demand (D i) (fun A => (f A)^2) + s^2 * demand (D i) 1) := by
      rw [signal,mul_sum]
      refine sum_le_sum fun i hi => ?_
      have h := estimate (D i) (response G c) (-s)
      rw [constant_response (D i) G (fit i hi),neg_sq] at h
      rw [show 2*s*((((D i).base.card):ℚ)-1) =
        2*(-s)*(1-((D i).base.card:ℚ)) by ring]
      exact h
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add_left bound _

theorem sharp (fit : ∀ i ∈ I, Fits (D i) (cheap N (activeRows N j)))
    (cap : Enough N j I D) (hs : 0 < spend I D) (w : ℕ →₀ ℚ) (hw : allowed N w) :
    (signal I D)^2 ≤ spend I D * energy N (activeRows N j) w := by
  have h := global_estimate N j I D fit cap w hw (signal I D / spend I D)
  field_simp at h
  linarith

def supply (n r : ℕ) := ∃ (I : Finset ℕ) (D : ℕ → Design),
  (∀ i ∈ I, Fits (D i) (cheap n (activeRows n r))) ∧ Enough n r I D ∧
    0 < spend I D ∧ 2 * spend I D ≤ (signal I D)^2

theorem all_weights (h : supply N j) (w : ℕ →₀ ℚ) (hw : allowed N w) :
    2 ≤ energy N (activeRows N j) w := by
  obtain ⟨J,F,fit,cap,hs,h⟩ := h
  rw [mul_comm] at h
  exact le_of_mul_le_mul_left (h.trans (sharp N j J F fit cap hs w hw)) hs

theorem uniform (K : ℕ) (hj : 3 ≤ j)
    (h : ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
       Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j → supply (2*m) j) :
    ¬ Prepared := by
  rw [jointReduction]
  intro hg
  obtain ⟨m,hm,hk,hn,h4,hs,hr,hf,he⟩ := hg j hj K
  have ho := (complete (2*m) j (by omega)).mpr
    (all_weights _ _ (h m hm hk hn h4 hs hr hf))
  exact (obstruction_iff _ _ (by omega)).mp ho he

theorem dose (fit : ∀ i ∈ I, Fits (D i) (cheap N (activeRows N j)))
    (cap : Enough N j I D) (hi : 0 < I.card)
    (hb : ∀ i ∈ I, (D i).base.card = 4)
    (ha : ∀ i ∈ I, (D i).sets.card = 6)
    (hp : ∀ i ∈ I, ∀ B ∈ (D i).sets, B.card = 2)
    (w : ℕ →₀ ℚ) (hw : allowed N w) :
    9 * (I.card:ℚ) ≤ 29 * energy N (activeRows N j) w := by
  have cost (i : ι) (h : i ∈ I) : demand (D i) 1 = 29 := by
    have t : (∑ B ∈ (D i).sets, (2:ℚ)^B.card) = 24 := by
      rw [sum_congr rfl (g:=fun _ => (2:ℚ)^2) (fun B hB => by rw [hp i h B hB])]
      norm_num [ha i h]
    rw [fee,t,hb i h]
    norm_num
  have hc : spend I D = (I.card:ℚ) * 29 := by
    rw [spend,sum_congr rfl cost]
    simp
  have ht : signal I D = (I.card:ℚ) * 3 := by
    unfold signal
    rw [sum_congr rfl (g:=fun _ => (3:ℚ)) (fun i h => by norm_num [hb i h])]
    simp
  have hq : 0 < (I.card:ℚ) := by exact_mod_cast hi
  have he := sharp N j I D fit cap (by rw [hc]; positivity) w hw
  rw [hc,ht] at he
  apply le_of_mul_le_mul_left _ hq
  nlinarith only [he]

end Xinghan.Marker
