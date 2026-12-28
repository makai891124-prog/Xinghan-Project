import FourteenSignedSumEdges

/-! 将同一顶点在不同边上的系数先相加。无关分量、反向边、重复出现和孤立顶点均无需另行处理。 -/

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


noncomputable def atEnd (W : V → V → Int) (p : V → Bool) (x y : V) :=
  one (p x) * W x y + one (p y) * W y x

noncomputable def row (D : List (Edge V)) (W : V → V → Int) (v : V) :=
  total D (fun x y => (if x = v then W x y else 0) + (if y = v then W y x else 0))

theorem raise (h : p v = false) (D : List (Edge V)) (W : V → V → Int) :
    total D (atEnd W (raiseBit v p)) = row D W v + total D (atEnd W p) := by
  unfold row
  rw [← total_add]
  apply total_on
  intro x y _
  by_cases a : x = v <;> by_cases b : y = v <;>
    simp [atEnd,one,raiseBit,a,b,h] <;> omega

def inside (s : List V) (D : List (Edge V)) := ∀ x y, (x,y) ∈ D → x ∈ s ∧ y ∈ s

def balanced (D : List (Edge V)) (W : V → V → Int) := ∀ x, row D W x % 2 = 0

theorem outside (a : inside s D) (b : v ∉ s) : row D W v = 0 := by
  unfold row
  rw [← total_zero D]
  apply total_on
  intro x y h
  obtain ⟨m,n⟩ := a x y h
  have u : x ≠ v := fun e => b (e ▸ m)
  have w : y ≠ v := fun e => b (e ▸ n)
  simp [u,w,total_zero]

theorem test (s : List V) (nd : s.Nodup) (D : List (Edge V)) (W : V → V → Int) :
    acc (switchCube s) (fun p => phase (total D (atEnd W p))) =
      2 ^ s.length * mark (∀ v ∈ s, row D W v % 2 = 0) := by
  induction s with
  | nil =>
    have h : atEnd W (fun _ => false) = fun _ _ => 0 := by funext x y; simp [atEnd,one]
    simp [switchCube,acc,h,total_zero,phase,mark]
  | cons v l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have step := Xinghan.SignCube.total_cons v l (fun p => phase (total D (atEnd W p)))
    change acc _ _ = acc _ _ + acc _ _ at step
    have u : acc (switchCube l) (fun p => phase (total D (atEnd W (raiseBit v p)))) =
        acc (switchCube l) (fun p => phase (row D W v) * phase (total D (atEnd W p))) := by
      apply change
      intro p m
      rw [raise (cube_off m fresh),split]
    rw [step,u,factor,ih nd,List.length_cons,Int.pow_succ]
    by_cases h : row D W v % 2 = 0 <;> simp [phase,mark,h] <;> split <;> omega

theorem vertices (a : inside s D) (nd : s.Nodup) (W : V → V → Int) :
    acc (switchCube s) (fun p => phase (total D (atEnd W p))) =
      2 ^ s.length * mark (balanced D W) := by
  have h : (∀ v ∈ s, row D W v % 2 = 0) ↔ balanced D W := by
    refine ⟨fun u v => ?_,fun r v _ => r v⟩
    by_cases m : v ∈ s
    · exact u v m
    · rw [outside a m]; rfl
  rw [test s nd,h]

end Xinghan.Joint.SignedSum
