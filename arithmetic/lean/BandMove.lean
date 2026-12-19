import Reduction
namespace Xinghan.Move
open Finset

def band (t : ℕ) := Ico (40*t) (48*t)
def mirror (t : ℕ) := Ioc (52*t) (60*t)
def shifted (t n : ℕ) := Ico (40*t+(n-100*t)) (48*t+(n-100*t))
def pairs (t n : ℕ) := (band t).filter fun x => x.Prime ∧ (n-x).Prime

variable {t n j : ℕ}

theorem widths (t n : ℕ) :
    (band t).card = 8*t ∧ (mirror t).card = 8*t ∧ (shifted t n).card = 8*t := by
  simp only [band,mirror,shifted,Nat.card_Ico,Nat.card_Ioc]
  omega

theorem reflects (hl : 100*t ≤ n) (x : ℕ) :
    x ∈ shifted t n ↔ n-x ∈ mirror t ∧ x ≤ n := by
  simp only [shifted,mirror,mem_Ico,mem_Ioc]
  omega

theorem reflected_sum (hl : 100*t ≤ n) (r : ℕ → ℝ) :
    ∑ x ∈ shifted t n, r x = ∑ y ∈ mirror t, r (n-y) := by
  apply sum_bij' (fun x _ => n-x) (fun y _ => n-y)
  · exact fun i hi => ((reflects hl _).mp hi).1
  · intro y hy
    simp only [mirror,mem_Ioc] at hy
    simp only [shifted,mem_Ico]
    omega
  · intro x hx
    exact Nat.sub_sub_self ((reflects hl x).mp hx).2
  · intro y hy
    simp only [mirror,mem_Ioc] at hy
    omega
  · intro x hx
    rw [Nat.sub_sub_self ((reflects hl x).mp hx).2]

theorem inside (hj : 3 ≤ j) (hl : 100*t ≤ n) (hu : n ≤ 101*t) :
    pairs t n ⊆ windows n j := by
  intro p hp
  obtain ⟨h,hp,_⟩ := mem_filter.mp hp
  simp only [band,mem_Ico] at h
  have a := Nat.mul_le_mul_right p hj
  have b := Nat.mul_le_mul_right (n-p) hj
  rw [Nat.mul_sub j] at b
  apply mem_filter.mpr
  rw [Nat.sub_mul,one_mul]
  exact ⟨mem_range.mpr (by omega),hp,by omega,by omega⟩

theorem vacant (hj : 3 ≤ j) (hl : 100*t ≤ n) (hu : n ≤ 101*t)
    (hn : j^3 < n) (h4 : 4 ∣ n) (hc : certificate n j) : pairs t n = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p h
  exact noPairOfCertificate n j hj hn h4 hc p (inside hj hl hu h) (mem_filter.mp h).2.2

theorem tail (r : ℕ → ℝ) (a b : ℕ) {B : ℝ} (_hb : 0 ≤ B)
    (hr : ∀ x ∈ Ico a b, |r x| ≤ B) :
    |∑ x ∈ Ico a b, r x| ≤ (↑(b-a):ℝ)*B := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  have g := sum_le_sum hr
  simpa only [sum_const,nsmul_eq_mul,Nat.card_Ico] using g

theorem transfer (hl : 100*t ≤ n) (hu : n ≤ 101*t)
    (r : ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (hr : ∀ x ∈ band t ∪ shifted t n, |r x| ≤ B) :
    |(∑ y ∈ mirror t, r (n-y)) - ∑ x ∈ band t, r x| ≤ 2*(↑(n-100*t):ℝ)*B := by
  rw [← reflected_sum hl]
  let a := 40*t
  let b := 48*t
  let d := n-100*t
  have hab : a+d ≤ b := by unfold a b d; omega
  have s : (∑ x ∈ Ico a b, r x) =
      (∑ x ∈ Ico a (a+d), r x) + ∑ x ∈ Ico (a+d) b, r x :=
    (sum_Ico_consecutive r (by omega) hab).symm
  have s' : (∑ x ∈ Ico (a+d) (b+d), r x) =
      (∑ x ∈ Ico (a+d) b, r x) + ∑ x ∈ Ico b (b+d), r x :=
    (sum_Ico_consecutive r hab (by omega)).symm
  have e : (∑ x ∈ shifted t n, r x) - ∑ x ∈ band t, r x =
      (∑ x ∈ Ico b (b+d), r x) - ∑ x ∈ Ico a (a+d), r x := by
    change (∑ x ∈ Ico (a+d) (b+d), r x) - (∑ x ∈ Ico a b, r x) = _
    rw [s,s']
    ring
  have pa := tail r a (a+d) hb (fun x h => hr x (mem_union_left _
    (mem_Ico.mpr ⟨(mem_Ico.mp h).1, (mem_Ico.mp h).2.trans_le hab⟩)))
  have pb := tail r b (b+d) hb (fun x h => hr x (mem_union_right _
    (mem_Ico.mpr ⟨hab.trans (mem_Ico.mp h).1,(mem_Ico.mp h).2⟩)))
  rw [Nat.add_sub_cancel_left] at pa pb
  rw [e]
  exact (abs_sub _ _).trans (by change _ ≤ 2*(d:ℝ)*B; linarith)

end Xinghan.Move
