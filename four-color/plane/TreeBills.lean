import TreeIsolate

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

variable {p q e f : List (ℕ × ℕ)} {D : ℕ}

abbrev Stamp := List (ℕ × ℕ)

def tariff (a b c : ℕ) (p : Stamp) : ℕ :=
  if p = highBlock then a else if p = lowBlock then b else c

def bill (r : Stamp → ℕ) : ℕ → Stamp → ℕ
  | 0,_ => 1
  | k+1,p => r (p.take 3) * bill r k (p.drop 3)

theorem block_length : highBlock.length = 3 ∧ lowBlock.length = 3 := ⟨rfl,rfl⟩
theorem block_distinct : highBlock ≠ lowBlock := by decide

lemma in_both (d : 1 ≤ D) : highBlock ∈ pool D 3 ∧ lowBlock ∈ pool D 3 := by
  have h : deg tripleL ≤ D+1 := by change 2 ≤ _; omega
  exact ⟨in_pool.mpr ⟨bounded_pair (T:=tripleL) (U:=tripleL) (by rfl) h,rfl⟩,
    in_pool.mpr ⟨bounded_pair (T:=tripleL) (U:=tripleR) (by rfl) h,rfl⟩⟩

lemma pool_join (D m n : ℕ) : pool D (m+n) = joinPairs (pool D m) (pool D n) := by
  ext x
  rw [in_pool,joinPairs,Finset.mem_image]
  constructor
  · rintro ⟨g,h⟩
    have t := List.take_append_drop m x
    refine ⟨(x.take m,x.drop m),Finset.mem_product.mpr ⟨in_pool.mpr ⟨?_,?_⟩,
      in_pool.mpr ⟨?_,?_⟩⟩,t⟩
    · intro i k
      apply g i
      rw [←t]
      exact List.mem_append.mpr (.inl k)
    · rw [List.length_take,h]; omega
    · intro i k
      apply g i
      rw [←t]
      exact List.mem_append.mpr (.inr k)
    rw [List.length_drop,h]; omega
  rintro ⟨⟨p,q⟩,d,rfl⟩
  obtain ⟨k,l⟩ := Finset.mem_product.mp d
  obtain ⟨s,u⟩ := in_pool.mp k
  obtain ⟨t,v⟩ := in_pool.mp l
  exact ⟨fun i h => (List.mem_append.mp h).elim (s i) (t i),by rw [List.length_append,u,v]⟩

theorem divide_pool (D m n : ℕ) (f : Stamp → ℕ) :
    (∑ x ∈ pool D (m+n), f x) =
      ∑ p ∈ pool D m, ∑ q ∈ pool D n, f (p ++ q) := by
  have h : Set.InjOn (fun a : Stamp × Stamp => a.1 ++ a.2) ↑(pool D m ×ˢ pool D n) := by
    intro p a q b t
    have u := (in_pool.mp (Finset.mem_product.mp a).1).2
    have v := (in_pool.mp (Finset.mem_product.mp b).1).2
    obtain ⟨i,j⟩ := List.append_inj t (u.trans v.symm)
    exact Prod.ext i j
  rw [pool_join,joinPairs,Finset.sum_image h,Finset.sum_product]

lemma bill_cons (r : Stamp → ℕ) (k : ℕ) (h : p.length = 3) (q : Stamp) :
    bill r (k+1) (p ++ q) = r p * bill r k q := by
  rw [bill,←h,List.take_left,List.drop_left]

end Canopy

end Xinghan.Plane
