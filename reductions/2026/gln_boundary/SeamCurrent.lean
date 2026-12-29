import SeamContraction
import SeamInside

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
variable {m : ℕ}
open Classical

/-!
Bidegrees at external slots are forced as *integers*.
At an internal edge there is one possible quotient jump of 3,
and this jump is allowed only when that edge carries a dot.
-/

lemma all_powers (e : ℕ) :
    (∑ a, p.c a ^ e) = if e % 3 = 0 then 1 else 0 := by
  simp_rw [← p.power_reduce _ e]
  rcases (show e%3=0 ∨ e%3=1 ∨ e%3=2 by omega) with h|h|h
  · rw [ite_eq_left h,h]
    simpa only [pow_zero] using p.sum_one
  · rw [h]
    simpa using p.sum_c
  · rw [h]
    simpa using p.sum_c_sq

def Compatible (s : Side n m) (a : Word m) (d : Word n)
    (t : Fin s.vertices → Phase) : Prop :=
  (∀ i, (s.rim t i).val + (d i).val = 2) ∧
    ∀ e, (s.ends t true e).val + (s.ends t false e).val + (a e).val = 2 ∨
      (s.ends t true e).val + (s.ends t false e).val + (a e).val = 5

lemma corner_check (s : Side n m) (t : Fin s.vertices → Phase) (a : Word m) (d : Word n) :
    p.cornerProduct s t d a = if Compatible s a d t then 1 else 0 := by
  have hb (i : Fin n) : rimPower s t d i % 3 = 0 ↔
      (s.rim t i).val + (d i).val = 2 := by
    have := (s.rim t i).isLt
    have := (d i).isLt
    unfold rimPower
    omega
  have hc (e : Fin m) : corePower s t a e % 3 = 0 ↔
      (s.ends t true e).val + (s.ends t false e).val + (a e).val = 2 ∨
      (s.ends t true e).val + (s.ends t false e).val + (a e).val = 5 := by
    have := (s.ends t true e).isLt
    have := (s.ends t false e).isLt
    have := (a e).isLt
    unfold corePower
    omega
  simp only [cornerProduct,p.all_powers,hb,hc,Finset.prod_boole,Finset.mem_univ,
    true_implies,Compatible]
  have hand (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] :
      (if P then (1 : K) else 0) * (if Q then 1 else 0) = (if P ∧ Q then 1 else 0) := by
    by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]
  exact @hand _ _ _ _ (Classical.propDecidable (Compatible s a d t))

theorem parity_sum (s : Side n m) (a : Word m) (d : Word n) :
    p.readSide s a d =
      ∑ t : Fin s.vertices → Phase, if Compatible s a d t then (1 : K) else 0 := by
  rw [p.contraction]
  exact Finset.sum_congr rfl fun _ _ => p.corner_check _ _ _ _

def high (s : Side n m) (a : Word m) (t : Fin s.vertices → Phase) :=
  Finset.univ.filter (fun e : Fin m =>
    (s.ends t true e).val + (s.ends t false e).val + (a e).val = 5)

lemma high_marked (s : Side n m) (a : Word m) (t : Fin s.vertices → Phase) :
    high s a t ⊆ Finset.univ.filter (fun e => a e ≠ 0) := by
  intro e he
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  have h := (Finset.mem_filter.mp he).2
  have := (s.ends t true e).isLt
  have := (s.ends t false e).isLt
  intro hz
  rw [hz,Fin.val_zero] at h
  omega

theorem global_budget {s : Side n m} {a : Word m} {d : Word n} {t : Fin s.vertices → Phase}
    (h : Compatible s a d t) :
    cost d + cost a = n + 3*(high s a t).card := by
  have hr : cost (s.rim t) + cost d = 2*n := by
    rw [cost,cost,← Finset.sum_add_distrib]
    simp [h.1,mul_comm]
  have he (e : Fin m) :
      (s.ends t true e).val + (s.ends t false e).val + (a e).val =
        2 + (if e ∈ high s a t then 3 else 0) := by
    simp only [high,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases h.2 e with hz|hz <;> simp [hz]
  have ht : cost (s.ends t true) + cost (s.ends t false) + cost a =
      2*m + 3*(high s a t).card := by
    unfold cost
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    simp only [he, Finset.sum_add_distrib, ← Finset.sum_filter]
    simp [mul_comm]
  have := total_height s t
  omega

theorem witnessed_budget (s : Side n m) (a : Word m) (d : Word n)
    (h : p.readSide s a d ≠ 0) :
    ∃ t, Compatible s a d t ∧ cost d + cost a = n + 3*(high s a t).card := by
  rw [p.parity_sum] at h
  obtain ⟨t,_,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hx : Compatible s a d t := by
    by_contra hn
    exact ht (ite_eq_right hn)
  exact ⟨t,hx,global_budget hx⟩

theorem unmarked_region (s : Side n m) (d : Word n)
    (h : p.readSide s (fun _ => 0) d ≠ 0) : cost d = n := by
  obtain ⟨t,_,he⟩ := p.witnessed_budget _ _ _ h
  have hz : high s (fun _ => 0) t = ∅ :=
    Finset.subset_empty.mp (by simpa using high_marked s (fun _ => 0) t)
  simpa only [cost, Fin.val_zero,Finset.sum_const_zero,add_zero,hz,
    Finset.card_empty,mul_zero] using he

end Palette
end Xinghan.Boundary
