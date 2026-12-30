import TreeGarden

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {u v : List Bool} {d f : Bool} {G H : Finset Shape}

def lot : ℕ → Finset Shape
  | 0 => {leaf}
  | t+1 => garden (lot t)

lemma lot_deg (t : ℕ) : uniform (lot t) t := by
  induction t with
  | zero => simp [uniform,lot,deg]
  | succ t ih => exact garden_uniform ih

theorem lot_lower (t : ℕ) : 4^t ≤ (lot t).card * (t+1)^2 := by
  induction t with
  | zero => simp [lot]
  | succ t ih =>
    have g := growth_step (lot_deg t)
    calc
      _ = 4^t * 4 := pow_succ _ _
      _ ≤ (lot t).card * (t+1)^2 * 4 := Nat.mul_le_mul_right _ ih
      _ ≤ (lot t).card * (t+1)^2 * 4 + 2*t*(lot t).card := Nat.le_add_right _ _
      _ = (lot t).card * (2*t+1) * 2 * (t+2) := by ring
      _ ≤ (garden (lot t)).card * (t+2) * (t+2) := Nat.mul_le_mul_right _ g
      _ = _ := by rw [lot,pow_two,mul_assoc]

lemma into_pool {t : ℕ} (k : TreeGoal) (h : uniform G t) :
    G.card * G.card ≤ (accepted (t+1)).card := by
  let f : Shape × Shape → List (ℕ × ℕ) := fun q => paired q.1 q.2
  have d ⦃q : Shape × Shape⦄ (e : q ∈ G ×ˢ G) : deg q.1 = deg q.2 :=
    (h _ (Finset.mem_product.mp e).1).trans (h _ (Finset.mem_product.mp e).2).symm
  rw [←Finset.card_product]
  apply Finset.card_le_card_of_injOn f
  · intro q e
    refine accepted_iff.mpr ⟨?_,_,_,d e,k _ _ (d e),rfl⟩
    exact (paired_len (d e)).trans (congrArg (· + 1) (h _ (Finset.mem_product.mp e).1))
  intro q e r j y
  obtain ⟨a,b⟩ := paired_unique (d e) (d j) y
  exact Prod.ext a b

theorem full_growth (k : TreeGoal) (h : 0 < n) :
    16^n ≤ 16 * n^4 * (accepted n).card := by
  cases n with
  | zero => omega
  | succ t =>
    have g := Nat.pow_le_pow_left (lot_lower t) 2
    calc
      _ = 16 * (4^t)^2 := by rw [pow_right_comm,pow_succ' 16 t]; rfl
      _ ≤ 16 * ((lot t).card * (t+1)^2)^2 := Nat.mul_le_mul_left _ g
      _ = 16 * (t+1)^4 * ((lot t).card * (lot t).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (into_pool k (lot_deg t))

end Canopy

end Xinghan.Plane
