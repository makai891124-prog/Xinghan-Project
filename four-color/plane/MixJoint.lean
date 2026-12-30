import MixPick

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}


variable {P : D → Prop} {p : I → ℚ} {q : J → ℚ} {A : I → D → ℚ} {B : J → D → ℚ}
variable {k : I} {l : J} [Fintype D] [Fintype I] [Fintype J]


structure Table (P : D → Prop) (w : D → ℚ) (p : I → ℚ) (A : I → D → ℚ) : Prop where
  nn : ∀ k, 0 ≤ p k
  single : ∀ k, p k ≠ 0 → ∃ x, Pick P (A k) x ∧ 0 < w x
  mean : ∀ x, P x → ∑ k, p k * A k x = w x

def joint (P : D → Prop) (w : D → ℚ) (p : I → ℚ) (q : J → ℚ)
    (A : I → D → ℚ) (B : J → D → ℚ) (k : I) (l : J) : ℚ :=
  (p k * q l) * ∑ x, if P x then A k x * B l x / w x else 0

omit [Fintype I] [Fintype J] in
lemma joint_swap (k : I) (l : J) :
    joint P w p q A B k l = joint P w q p B A l k := by
  simp only [joint,mul_comm]

omit [Fintype I] [Fintype J] in
lemma joint_pick (h : Pick P (A k) x) (l : J) :
    joint P w p q A B k l = p k * (q l * B l x) / w x := by
  rw [joint,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · rw [ite_eq_left h.mem,h.full,one_mul,← mul_div_assoc,mul_assoc]
  intro y _ n
  split
  next a => rw [h.rest y a n,zero_mul,zero_div]
  rfl

omit [Fintype I] [Fintype J] in
lemma joint_live (d : joint P w p q A B k l ≠ 0) : p k ≠ 0 ∧ q l ≠ 0 := by
  constructor
  · intro e
    exact d (by rw [joint,e,zero_mul,zero_mul])
  intro e
  exact d (by rw [joint,e,mul_zero,zero_mul])

lemma joint_same (t : Table P w p A) (r : Table P w q B)
    (d : joint P w p q A B k l ≠ 0) (e : P x) : A k x = B l x := by
  obtain ⟨y,h,_⟩ := t.single k (joint_live d).1
  obtain ⟨z,j,_⟩ := r.single l (joint_live d).2
  have u : y = z := by
    by_contra b
    exact d (by rw [joint_pick h,j.rest y h.mem b,mul_zero,mul_zero,zero_div])
  subst z
  exact h.agree j e

lemma joint_nn (t : Table P w p A) (r : Table P w q B) (k : I) (l : J) :
    0 ≤ joint P w p q A B k l := by
  by_cases d : joint P w p q A B k l = 0
  · exact d.ge
  obtain ⟨y,h,v⟩ := t.single k (joint_live d).1
  have e := joint_same t r d h.mem
  rw [joint_pick h,←e,h.full,mul_one]
  exact div_nonneg (mul_nonneg (t.nn k) (r.nn l)) v.le

end Marginal

end Xinghan.Plane
