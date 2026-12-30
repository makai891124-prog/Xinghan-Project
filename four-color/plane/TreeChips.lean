import TreeWindows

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

/-- Use only integers. A symbol i costs i+1 binary digits. -/
def chips (D i : ℕ) := 2^(D+1-i)

def pockets (D : ℕ) := (Finset.range (D+2)) ×ˢ (Finset.range (D+2))

def price (D : ℕ) (s : List ℕ) := (s.map (chips D)).prod

def coins (D : ℕ) (p : List (ℕ × ℕ)) :=
  price D (p.map Prod.fst) * price D (p.map Prod.snd)

def bank (D : ℕ) (V : Finset (List (ℕ × ℕ))) := ∑ p ∈ V, coins D p

def unitSize (D : ℕ) := 4^D

def boundedBy (D : ℕ) (p : List (ℕ × ℕ)) := ∀ e ∈ p, e ∈ pockets D

lemma coins_join (D : ℕ) (p q : List (ℕ × ℕ)) :
    coins D (p ++ q) = coins D p * coins D q := by
  simp only [coins,price,List.map_append,List.prod_append]
  ring

lemma price_undo (d : s.sum ≤ D+1) : price D s * 2^s.sum = (2^(D+1))^s.length := by
  induction s with
  | nil => simp [price]
  | cons a t ih =>
    rw [List.sum_cons] at d
    have g := ih (by omega)
    have f : chips D a * 2^a = 2^(D+1) := by
      rw [chips,←pow_add,Nat.sub_add_cancel (by omega)]
    have j : price D (a::t) = chips D a * price D t := rfl
    rw [j,List.sum_cons,pow_add,List.length_cons,pow_succ]
    calc
      _ = (price D t * 2^t.sum) * (chips D a * 2^a) := by ring
      _ = _ := by rw [g,f]

lemma price_print (g : deg T ≤ D+1) :
    price D (digits T) = 2 * (2^D)^(deg T+1) := by
  have e : (digits T).sum = deg T := by rw [digits,print_sum,Nat.add_zero]
  have h := price_undo (D:=D) (s:=digits T) (by omega)
  rw [e,digits,print_length,pow_succ 2 D,mul_pow,pow_succ 2 (deg T)] at h
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^deg T by exact Nat.pow_pos (by decide))
  rw [digits,h]
  ring

lemma coin_pair (j : deg T = deg U) (g : deg T ≤ D+1) :
    coins D (paired T U) = 4 * unitSize D ^ (deg T + 1) := by
  rw [coins,(two_projections j).1,(two_projections j).2,price_print g,
    price_print (show deg U ≤ D+1 by omega),←j,unitSize]
  have h : 4^D = 2^D*2^D := by rw [←mul_pow]; rfl
  rw [h,mul_pow]
  ring

lemma bounded_pair (j : deg T = deg U) (g : deg T ≤ D+1) :
    boundedBy D (paired T U) := by
  intro e h
  have f := List.le_sum_of_mem (List.mem_map_of_mem (f:=Prod.fst) h)
  have s := List.le_sum_of_mem (List.mem_map_of_mem (f:=Prod.snd) h)
  rw [(two_projections j).1,digits,print_sum] at f
  rw [(two_projections j).2,digits,print_sum] at s
  simp only [pockets,Finset.mem_product,Finset.mem_range]
  omega

end Canopy

end Xinghan.Plane
