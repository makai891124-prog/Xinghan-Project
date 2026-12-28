import FourteenThreeScalesResult

/-! 所有边出现位置都有独立的选取位。整数求和允许先消去任意一类未知量。 -/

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


def parts : List X → List (List X)
  | [] => [[]]
  | a::l => parts l ++ (parts l).map (List.cons a)

theorem selected {ys : List X} : ys ∈ parts xs ↔ ys.Sublist xs := by
  constructor
  · induction xs generalizing ys with
    | nil => simp [parts]
    | cons a l ih =>
      rw [parts,List.mem_append,List.mem_map]
      rintro (m|⟨zs,m,rfl⟩)
      · exact (ih m).cons _
      · exact (ih m).cons_cons _
  · intro h
    induction h with
    | slnil => simp [parts]
    | cons _ _ ih => exact List.mem_append_left _ ih
    | cons_cons _ _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def acc (xs : List X) (f : X → Int) := (xs.map f).sum

theorem change (h : ∀ x ∈ xs, f x = g x) : acc xs f = acc xs g :=
  congrArg List.sum (List.map_congr_left h)

theorem exchange (xs : List X) (ys : List Y') (f : X → Y' → Int) :
    acc xs (fun x => acc ys (f x)) = acc ys (fun y => acc xs fun x => f x y) :=
  sum_swap xs ys f

theorem factor (xs : List X) (a : Int) (f : X → Int) :
    acc xs (fun x => a * f x) = a * acc xs f := sum_scale xs f a

theorem zero (h : ∀ x ∈ xs, f x = 0) : acc xs f = 0 := sum_zero h

theorem nn (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ acc xs f := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a l ih =>
    exact Int.add_nonneg (h a List.mem_cons_self) (ih fun x m => h x (List.mem_cons_of_mem _ m))

theorem positive (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 < acc xs f ↔ ∃ x ∈ xs, 0 < f x := by
  induction xs with
  | nil => simp [acc]
  | cons a l ih =>
    have ht : ∀ x ∈ l, 0 ≤ f x := fun x m => h x (List.mem_cons_of_mem _ m)
    have hn := nn ht
    have ha := h a List.mem_cons_self
    change 0 < f a + acc l f ↔ _
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,← ih ht]
    omega

noncomputable def mark (P : Prop) : Int := if P then 1 else 0

theorem marked (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> omega

theorem yes (P : Prop) : 0 < mark P ↔ P := by by_cases h : P <;> simp [mark,h]

end Xinghan.Joint.SignedSum
