import TreeCommon

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

def listens (T : Shape) (x : List Digit) : ℕ := if x ∈ menu T then 1 else 0

lemma audience_sum (G : Finset Shape) (x : List Digit) :
    audience G x = ∑ T ∈ G, listens T x := Finset.card_filter _ _

lemma one_total (j : deg T = n) :
    (∑ x ∈ scripts (n+1), listens T x) = 3 * 2^n := by
  subst n
  have h : (scripts (deg T + 1)).filter (fun x => x ∈ menu T) = menu T := by
    ext x
    rw [Finset.mem_filter,and_iff_right_of_imp (fun k => all_listed T k)]
  unfold listens
  rw [←Finset.card_filter,h,menu_size]

lemma overlap_sum (j : deg T = n) (U : Shape) :
    (∑ x ∈ scripts (n+1), listens T x * listens U x) = overlap T U := by
  subst n
  have h : (scripts (deg T+1)).filter (fun x => x ∈ menu T ∧ x ∈ menu U) =
      menu T ∩ menu U := by
    ext x
    rw [Finset.mem_filter,Finset.mem_inter]
    exact and_iff_right_of_imp (fun k => all_listed T k.1)
  rw [overlap,←h,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases f : x ∈ menu T <;> simp [listens,f]

lemma first_census (k : uniform G m) :
    (∑ x ∈ scripts (m+1), audience G x) = G.card * (3 * 2^m) := by
  simp only [audience_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_const_nat (fun t h => one_total (k t h))

lemma second_census (k : uniform G m) :
    (∑ x ∈ scripts (m+1), (audience G x)^2) =
      ∑ q ∈ G ×ˢ G, overlap q.1 q.2 := by
  simp only [audience_sum,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T h
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun U _ => by simpa only [mul_comm (listens U _)] using overlap_sum (k T h) U)

theorem second_lower (k : uniform G m) :
    (G.card * (3 * 2^m))^2 ≤ 3^(m+1) * (∑ q ∈ G ×ˢ G, overlap q.1 q.2) := by
  have e := Finset.sum_mul_sq_le_sq_mul_sq (scripts (m+1))
    (fun _ => (1 : ℕ)) (audience G)
  simpa only [one_mul,one_pow,Finset.sum_const,smul_eq_mul,mul_one,script_size,first_census k,
    second_census k] using e

end Canopy

end Xinghan.Plane
