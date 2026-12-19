import MixedCore
namespace Xinghan.Tones
open Finset Parity

def fee (N : ℕ) (A : Pattern) : ℚ :=
  if A.card = 1 then 4/5
  else if A.card = 2 ∧ (∏ p ∈ A, p)^2 ≤ N then
    if (A.filter fun x => x^6 ≤ N).card = 1 then -3/5 else -2/5
  else 0

def value (N : ℕ) (A : Pattern) : ℚ := 1 - ∑ B ∈ A.powerset, fee N B

def edge (N x y : ℕ) : ℚ :=
  if (x*y)^2 ≤ N then (if (x^6 ≤ N ↔ y^6 ≤ N) then 2/5 else 3/5) else 0

variable {N x y z : ℕ}

theorem one : value N {x} = 1/5 := by
  have hs : ({x} : Pattern).powerset = {∅,{x}} := by
    change (insert x (∅ : Pattern)).powerset = _
    rw [powerset_insert,powerset_empty]
    simp
  rw [value,hs,sum_insert (by simp),sum_singleton]
  norm_num [fee]

theorem pair_fee (h : x ≠ y) : fee N {x,y} = -edge N x y := by
  by_cases hb : (x*y)^2 ≤ N <;> by_cases hx : x^6 ≤ N <;> by_cases hy : y^6 ≤ N <;>
    norm_num [fee,edge,h,hb,hx,hy,filter_insert,filter_singleton,prod_pair h]

theorem two (h : x ≠ y) :
    value N {x,y} = 1-2*(4/5)+edge N x y := by
  have hx : x ∉ ({y} : Pattern) := by simp [h]
  have he : ({y} : Pattern).powerset = {∅,{y}} := by
    change (insert y (∅ : Pattern)).powerset = _
    rw [powerset_insert,powerset_empty]
    simp
  rw [value,sum_powerset_insert hx,he]
  simp only [sum_insert (show (∅ : Pattern) ∉ ({ {y} } : Finset Pattern) by simp),sum_singleton]
  rw [pair_fee h]
  norm_num [fee]
  ring

theorem three (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    value N {x,y,z} = 1-3*(4/5)+edge N x y+edge N x z+edge N y z := by
  have hx : x ∉ ({y,z} : Pattern) := by simp [hxy,hxz]
  have hy : y ∉ ({z} : Pattern) := by simp [hyz]
  have ht : fee N {x,y,z} = 0 := by simp [fee,hx,hy]
  have he : ({z} : Pattern).powerset = {∅,{z}} := by
    change (insert z (∅ : Pattern)).powerset = _
    rw [powerset_insert,powerset_empty]
    simp
  rw [value,sum_powerset_insert hx]
  simp only [sum_powerset_insert hy,he,
    sum_insert (show (∅ : Pattern) ∉ ({ {z} } : Finset Pattern) by simp),sum_singleton]
  simp only [insert_empty_eq]
  rw [ht,pair_fee hxy,pair_fee hxz,pair_fee hyz]
  norm_num [fee]
  ring

theorem cheap (hx : x^6 ≤ N) (hy : y^3 ≤ N) : (x*y)^2 ≤ N := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    _ = x^6*(y^3)^2 := by ring
    _ ≤ N*N^2 := Nat.mul_le_mul hx (Nat.pow_le_pow_left hy _)
    _ = _ := by ring

theorem small (h : (x*y*z)^3 ≤ N^2) (he : N < (y*z)^2) : x^6 ≤ N := by
  by_contra! hx
  have hi := Nat.pow_lt_pow_left he (by decide : 3 ≠ 0)
  have a := Nat.mul_lt_mul_of_lt_of_lt hx hi
  have b := Nat.pow_le_pow_left h 2
  have hab : N*(N^3) < (N^2)^2 := by
    calc
      _ < x^6*((y*z)^2)^3 := a
      _ = ((x*y*z)^3)^2 := by ring
      _ ≤ _ := b
  exact (lt_irrefl _ (show N^4 < N^4 by convert hab using 1 <;> ring))

theorem missing (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hy : y^3 ≤ N) (hz : z^3 ≤ N) (h : (x*y*z)^3 ≤ N^2) (he : N < (y*z)^2) :
    value N {x,y,z} = -1/5 := by
  have ax := small h he
  have ay : ¬ y^6 ≤ N := fun u => he.not_ge (cheap u hz)
  have az : ¬ z^6 ≤ N := fun u => he.not_ge (by rw [mul_comm y z]; exact cheap u hy)
  rw [three hxy hxz hyz]
  norm_num [edge,he.not_ge,ax,ay,az,cheap ax hy,cheap ax hz]

theorem complete (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a : (x*y)^2 ≤ N) (b : (x*z)^2 ≤ N) (c : (y*z)^2 ≤ N) :
    (value N {x,y,z})^2 = 1/25 := by
  rw [three hxy hxz hyz]
  by_cases i : x^6 ≤ N <;> by_cases j : y^6 ≤ N <;> by_cases k : z^6 ≤ N <;>
    norm_num [edge,a,b,c,i,j,k]

end Xinghan.Tones
