import FourteenSignedSumPrism

/-! 任意给定第一位的带符号和非负。其严格正性完整刻画这一簇读数能否补全。 -/

namespace Xinghan.Joint.SignedSum

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}


theorem scale_nn {a b c d : Int} (h : a * b = c * d) (a₀ : 0 < a) (c₀ : 0 < c) (b₀ : 0 ≤ b) :
    0 ≤ d := by
  apply Int.le_of_mul_le_mul_left (a := c) _ c₀
  rw [Int.mul_zero,← h]
  exact Int.mul_nonneg (Int.le_of_lt a₀) b₀

theorem scale_pos {a b c d : Int} (h : a * b = c * d) (a₀ : 0 < a) (c₀ : 0 < c) :
    0 < d ↔ 0 < b := by
  constructor
  · intro x
    apply Int.lt_of_mul_lt_mul_left (a := a) _ (Int.le_of_lt a₀)
    rw [Int.mul_zero,h]
    exact Int.mul_pos c₀ x
  · intro x
    apply Int.lt_of_mul_lt_mul_left (a := c) _ (Int.le_of_lt c₀)
    rw [Int.mul_zero,← h]
    exact Int.mul_pos a₀ x

theorem nonnegative (a : inside s E) (nd : s.Nodup) (p : V → Bool) : 0 ≤ slice E p :=
  scale_nn (dual a nd p) (Int.pow_pos (by decide)) (Int.pow_pos (by decide))
    (nn fun _ _ => nn fun _ _ => marked _)

theorem extend (a : inside s E) (nd : s.Nodup) (p : V → Bool) :
    0 < slice E p ↔ ∃ q, proper E p q := by
  rw [scale_pos (dual a nd p) (Int.pow_pos (by decide)) (Int.pow_pos (by decide))]
  unfold count
  rw [positive (fun _ _ => nn fun _ _ => marked _)]
  constructor
  · rintro ⟨q,_,h⟩
    obtain ⟨t,_,u⟩ := (positive fun _ _ => marked _).mp h
    exact ⟨_,lower ((yes _).mp u)⟩
  · rintro ⟨q,h⟩
    obtain ⟨f,m,hf⟩ := cube_matches s q
    obtain ⟨g,n,hg⟩ := cube_matches s (base p q)
    refine ⟨f,m,(positive fun _ _ => marked _).mpr ⟨g,n,(yes _).mpr ?_⟩⟩
    intro x y e
    obtain ⟨i,j⟩ := a x y e
    have u := lift h x y e
    simp only [equation,atEnd,hf x i,hf y j,hg x i,hg y j]
    exact u

noncomputable def size (s : List V) (D : List (Edge V)) :=
  acc (switchCube s) (fun p => mark (kernel D p))

noncomputable def Z (s : List V) (E : List (Edge V)) :=
  acc (parts E) (fun D => (-1 : Int) ^ D.length * mark (closed D) * size s D)

theorem group (s : List V) (E : List (Edge V)) :
    Z s E = acc (switchCube s) (fun p => slice E p) := by
  unfold Z slice size term
  rw [exchange (switchCube s)]
  simp only [factor]

theorem zero_bound (a : inside s E) (nd : s.Nodup) : 0 ≤ Z s E := by
  rw [group]
  exact nn (fun p _ => nonnegative a nd p)

theorem four_iff (a : inside s E) (nd : s.Nodup) :
    0 < Z s E ↔ ∃ p q, proper E p q := by
  rw [group,positive (fun p _ => nonnegative a nd p)]
  constructor
  · rintro ⟨p,_,h⟩
    exact ⟨p,(extend a nd p).mp h⟩
  · rintro ⟨p,q,h⟩
    obtain ⟨f,m,hf⟩ := cube_matches s p
    refine ⟨f,m,(extend a nd f).mpr ⟨q,?_⟩⟩
    intro x y e
    obtain ⟨i,j⟩ := a x y e
    simp only [label,hf x i,hf y j]
    exact h x y e

end Xinghan.Joint.SignedSum
