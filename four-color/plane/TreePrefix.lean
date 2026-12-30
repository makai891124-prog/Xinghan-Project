import TreePower

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

/-- Unary runs in preorder. The natural number attached to each
    leaf counts the internal nodes opened since the previous leaf. -/
def printAt : Shape → ℕ → List ℕ
  | leaf, i => [i]
  | fork l r,i => printAt l (i+1) ++ printAt r 0

def digits (T : Shape) := printAt T 0

lemma print_length (T : Shape) (i : ℕ) : (printAt T i).length = deg T + 1 := by
  induction T generalizing i with
  | leaf => rfl
  | fork l r il ir => rw [printAt,List.length_append,il,ir,deg]; omega

lemma print_sum (T : Shape) (i : ℕ) : (printAt T i).sum = deg T + i := by
  induction T generalizing i with
  | leaf => simp [printAt,deg]
  | fork l r il ir => rw [printAt,List.sum_append,il,ir,deg]; omega

lemma drop_head (T : Shape) (i j : ℕ) (h : 0 < k) :
    (printAt T i).drop k = (printAt T j).drop k := by
  induction T generalizing i j k with
  | leaf =>
    cases k with
    | zero => omega
    | succ k => simp [printAt]
  | fork l r il _ =>
    rw [printAt,printAt,List.drop_append,List.drop_append,
      il _ (j+1) h,print_length,print_length]

lemma first_high (T : Shape) (i : ℕ) : ∃ j t, i ≤ j ∧ printAt T i = j :: t := by
  induction T generalizing i with
  | leaf => exact ⟨i,[],le_rfl,rfl⟩
  | fork l r il _ =>
    obtain ⟨j,t,d,e⟩ := il (i+1)
    exact ⟨j,_,by omega,by rw [printAt,e,List.cons_append]⟩

lemma head_fork (l r : Shape) (i : ℕ) (s t : List ℕ)
    (h : printAt leaf i ++ s = printAt (fork l r) i ++ t) : False := by
  obtain ⟨j,w,d,e⟩ := first_high l (i+1)
  simp only [printAt,e,List.cons_append,List.cons.injEq] at h
  omega

theorem print_prefix (T U : Shape) (i : ℕ)
    (h : printAt T i ++ s = printAt U i ++ t) : T = U ∧ s = t := by
  induction T generalizing U i s t with
  | leaf =>
    cases U with
    | leaf => exact ⟨rfl,List.append_cancel_left h⟩
    | fork l r => exact (head_fork _ _ _ _ _ h).elim
  | fork l r il ir =>
    cases U with
    | leaf => exact (head_fork _ _ _ _ _ h.symm).elim
    | fork u v =>
      rw [printAt,printAt,List.append_assoc,List.append_assoc] at h
      obtain ⟨rfl,e⟩ := il _ _ h
      obtain ⟨rfl,rfl⟩ := ir _ _ e
      exact ⟨rfl,rfl⟩

end Canopy

end Xinghan.Plane
