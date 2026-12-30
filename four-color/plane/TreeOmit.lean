import TreePool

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

def joinPairs (V W : Finset (List (ℕ × ℕ))) :=
  (V ×ˢ W).image (fun a => a.1 ++ a.2)

lemma bank_join (m : ℕ) (h : ∀ p ∈ V, p.length = m) (W : Finset (List (ℕ × ℕ))) :
    bank D (joinPairs V W) = bank D V * bank D W := by
  have e : Set.InjOn (fun a : List (ℕ × ℕ) × List (ℕ × ℕ) => a.1 ++ a.2) ↑(V ×ˢ W) := by
    intro p a q b t
    have u := h _ (Finset.mem_product.mp a).1
    have v := h _ (Finset.mem_product.mp b).1
    obtain ⟨i,j⟩ := List.append_inj t (u.trans v.symm)
    exact Prod.ext i j
  rw [bank,joinPairs,Finset.sum_image e,Finset.sum_product]
  simp only [coins_join,←Finset.mul_sum,←Finset.sum_mul,bank]

def omissions (D : ℕ) (q : List (ℕ × ℕ)) (n : ℕ) :=
  (pool D n).filter (fun p => avoids p q)

theorem missing_one (a : q ∈ pool D m) :
    bank D ((pool D m).erase q) + coins D q ≤ (16 * unitSize D)^m := by
  rw [bank,Finset.sum_erase_add _ _ a]
  exact pool_bound D m

theorem omission_step (D : ℕ) (q : List (ℕ × ℕ)) (m n : ℕ) :
    bank D (omissions D q (m+n)) ≤
    bank D ((pool D m).erase q) * bank D (omissions D q n) := by
  have k (u) (h : u ∈ (pool D m).erase q) :
      u.length = m := (in_pool.mp (Finset.mem_erase.mp h).2).2
  rw [←bank_join m k]
  apply Finset.sum_le_sum_of_subset
  intro p h
  obtain ⟨b,c⟩ := Finset.mem_filter.mp h
  obtain ⟨g,f⟩ := in_pool.mp b
  have t := List.take_append_drop m p
  refine Finset.mem_image.mpr ⟨(p.take m,p.drop m),Finset.mem_product.mpr ⟨?_,?_⟩,t⟩
  · refine Finset.mem_erase.mpr ⟨take_avoids c m,in_pool.mpr ⟨?_,?_⟩⟩
    · intro e r
      apply g e
      rw [←t]
      exact List.mem_append.mpr (.inl r)
    rw [List.length_take,f]; omega
  refine Finset.mem_filter.mpr ⟨in_pool.mpr ⟨?_,?_⟩,drop_avoids c m⟩
  · intro e r
    apply g e
    rw [←t]
    exact List.mem_append.mpr (.inr r)
  rw [List.length_drop,f]; omega

lemma omission_iter (D : ℕ) (q : List (ℕ × ℕ)) (m k : ℕ) :
    bank D (omissions D q (m*k)) ≤ bank D ((pool D m).erase q)^k := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,pow_zero]
    have a := pool_bound D 0
    rw [pow_zero] at a
    exact le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) a
  | succ k ih =>
    rw [Nat.mul_succ,add_comm,pow_succ']
    exact le_trans (omission_step D q m (m*k)) (Nat.mul_le_mul_left _ ih)

end Canopy

end Xinghan.Plane
