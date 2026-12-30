import TreeChips

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {p q e f : List (ℕ × ℕ)} {D : ℕ}

variable {V W Z : Finset (List (ℕ × ℕ))}

def pool (D : ℕ) : ℕ → Finset (List (ℕ × ℕ))
  | 0 => {[]}
  | n+1 => (pockets D ×ˢ pool D n).image (fun a => a.1 :: a.2)

lemma in_pool : p ∈ pool D n ↔ boundedBy D p ∧ p.length = n := by
  induction n generalizing p with
  | zero =>
    cases p <;> simp [pool,boundedBy]
  | succ n ih =>
    cases p with
    | nil => simp [pool]
    | cons x p =>
      rw [pool,Finset.mem_image]
      constructor
      · rintro ⟨⟨a,l⟩,h,e⟩
        obtain ⟨rfl,rfl⟩ := List.cons.inj (show a :: l = x :: p from e)
        obtain ⟨f,g⟩ := Finset.mem_product.mp h
        obtain ⟨b,d⟩ := ih.mp g
        exact ⟨fun e h => (List.mem_cons.mp h).elim (fun t => t.symm ▸ f) (b e),
          by rw [List.length_cons,d]⟩
      rintro ⟨b,d⟩
      refine ⟨(x,p),Finset.mem_product.mpr ⟨b x (by simp),ih.mpr ?_⟩,rfl⟩
      exact ⟨fun e h => b e (List.mem_cons_of_mem x h),Nat.succ.inj d⟩

lemma chip_total (D : ℕ) : (∑ i ∈ Finset.range (D+2), chips D i) + 1 = 2^(D+2) := by
  induction D with
  | zero => decide
  | succ D ih =>
    rw [Finset.sum_range_succ']
    have e : (fun k => chips (D+1) (k+1)) = chips D := by
      funext i
      simp [chips]
    rw [e,add_right_comm,ih,chips,Nat.sub_zero]
    ring

theorem pool_step (D n : ℕ) :
    bank D (pool D (n+1)) =
      (∑ i ∈ Finset.range (D+2), chips D i)^2 * bank D (pool D n) := by
  have h : Injective (fun a : (ℕ × ℕ) × List (ℕ × ℕ) => a.1 :: a.2) := by
    intro a b e
    exact Prod.ext (List.cons.inj e).1 (List.cons.inj e).2
  have one (a : ℕ × ℕ) (v) :
      coins D (a :: v) = chips D a.1 * chips D a.2 * coins D v := by
    simp only [coins,price,List.map_cons,List.prod_cons]
    ring
  rw [pool,bank,Finset.sum_image h.injOn,Finset.sum_product,pockets,Finset.sum_product]
  simp only [one,← Finset.mul_sum,← Finset.sum_mul,bank,pow_two]

theorem pool_bound (D n : ℕ) : bank D (pool D n) ≤ (16 * unitSize D)^n := by
  induction n with
  | zero => simp [pool,bank,coins,price]
  | succ n ih =>
    rw [pool_step,pow_succ' (16 * unitSize D) n,unitSize]
    have k := chip_total D
    have h : (2^(D+2) : ℕ)^2 = 16 * 4^D := by
      rw [pow_right_comm,pow_add,mul_comm]
      rfl
    apply Nat.mul_le_mul _ ih
    rw [←h]
    exact Nat.pow_le_pow_left (by omega :
      (∑ i ∈ Finset.range (D+2),chips D i) ≤ 2^(D+2)) 2

end Canopy

end Xinghan.Plane
