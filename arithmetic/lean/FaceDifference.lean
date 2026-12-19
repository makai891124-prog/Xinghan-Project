import Mathlib

namespace Xinghan.FaceDifference
open Finset
set_option maxHeartbeats 1250000

abbrev Mask := Finset ℕ
noncomputable def read (f : Mask → ℝ) (S : Mask) : ℝ :=
  ∑ T ∈ S.powerset, f T

theorem split (f : Mask → ℝ) (S : Mask) (p : ℕ) (hp : p ∉ S) :
    read f (insert p S) = read (fun T => f T + f (insert p T)) S := by
  unfold read
  rw [sum_powerset_insert hp,sum_add_distrib]

theorem inverse (S : Mask) (f : Mask → ℝ) :
    ∑ T ∈ S.powerset, (-1:ℝ)^T.card * read f T = (-1:ℝ)^S.card * f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [read]
  | @insert p S h ih =>
    rw [sum_powerset_insert h,← sum_add_distrib,card_insert_of_notMem h,pow_succ]
    have e : ∀ T ∈ S.powerset, (-1:ℝ)^T.card * read f T +
        (-1:ℝ)^(insert p T).card * read f (insert p T) =
        -((-1:ℝ)^T.card * read (fun D => f (insert p D)) T) := by
      intro T ht
      have nh : p ∉ T := fun a => h (mem_powerset.mp ht a)
      rw [card_insert_of_notMem nh,pow_succ,split f T p nh]
      unfold read
      rw [sum_add_distrib]
      ring
    rw [sum_congr rfl e,sum_neg_distrib,ih]
    ring

theorem pivot (f : Mask → ℝ) (R : Mask) (i : ℕ) (hi : i ∉ R) :
    ∑ T ∈ R.powerset, (-1:ℝ)^T.card * read f (insert i T) =
        (-1:ℝ)^R.card * (f R + f (insert i R)) := by
  refine Eq.trans ?_ (inverse R (fun T => f T + f (insert i T)))
  refine sum_congr rfl fun T ht => ?_
  rw [split f T i (fun a => hi (mem_powerset.mp ht a))]

theorem cascade (S : Mask) (f : Mask → ℝ) (c : ℝ)
    (h : ∀ T : Mask, T ⊆ S → T.Nonempty →
      ∃ i ∈ T, |f (T.erase i) + f T| ≤ c) :
    |f ∅| ≤ |f S| + S.card * c := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp
    obtain ⟨i,hi,hv⟩ := h S Subset.rfl ne
    have b := ih (S.erase i) (erase_ssubset hi)
      (fun T hs => h T (hs.trans (erase_subset i S)))
    have t := abs_sub (f (S.erase i) + f S) (f S)
    rw [add_sub_cancel_right] at t
    have eq : (S.card : ℝ) = ((S.erase i).card : ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one hi).symm
    rw [eq]
    linarith

theorem force (S : Mask) (f : Mask → ℝ) (h0 : f ∅ = 1) (ht : f S = 0)
    (c : ℝ) (hc : S.card * c < 1) :
    ∃ T : Mask, T ⊆ S ∧ T.Nonempty ∧ ∀ i ∈ T, c < |f (T.erase i) + f T| := by
  by_contra! he
  have b := cascade S f c he
  rw [h0,ht,abs_one,abs_zero,zero_add] at b
  exact (not_lt.mpr b) hc

theorem budget_step (x y u a b : ℝ)
    (hx : x ≤ a) (hy : y ≤ a) (hb : u + 2*a ≤ b) :
    u+x+y ≤ b := by linarith

theorem maynard_box :
    let d : ℝ := 5/10000
    let t : ℝ := 455/10000
    let u : ℝ := 683/10000
    40*d<t ∧ t<1/20-7*d ∧ 1/10+12*d-t<u ∧ u<1/10-4*d-(3/5)*t ∧
    22*(22735/1000000:ℝ)>1/2 ∧
    17*(22736/1000000:ℝ)+2*(8/100000:ℝ)<1/2+d-t-u := by
  norm_num

end Xinghan.FaceDifference
