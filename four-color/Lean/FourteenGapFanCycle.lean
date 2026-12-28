import FourteenPinsResult

/-! 沿中心相同的任意一列三角形把四处读数逐次加起来。开口时两端各留一个修正项。 -/

namespace Xinghan.Joint.GapFan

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

open Xinghan.Joint.Chambers (tri spread net)
variable {L M : Type} {R S : V → V → Prop} {g : V → Color}
open Xinghan.Joint.Wiring
variable {p q : Slot V → L} {i₁ i₂ i₃ i₄ : Slot V}
open Xinghan.Joint.Reading (faithful)
variable {α β : L} {l' : List V}

inductive run (G : Graph V) (x : V) : V → V → List V → Prop where
  | nil (a : V) : run G x a a []
  | cons {a b c : V} {l : List V} : tri G x a b → run G x b c l → run G x a c (b::l)

def word (p : Slot V → L) (x a : V) : List V → List L
  | [] => []
  | b::l => p (gap x a b) :: word p x b l

def rim (p : Slot V → L) (l : List V) := l.map (p ∘ vertex)

noncomputable def hit (α β : L) : Nat := if β = α then 1 else 0

theorem counts [DecidableEq L] (α β : L) (l : List L) :
    (β::l).count α = hit α β + l.count α := by
  simp [List.count_cons,hit,Nat.add_comm]

theorem per_page [DecidableEq L] (m : net G) (h : field G R p)
    (t : tri G u v w) (n : tri G x a b) (α : L) :
    (page p u v w).count α = hit α (p (vertex x)) + hit α (p (vertex a)) +
      hit α (p (vertex b)) + hit α (p (gap x a b)) := by
  rw [(same_page m h t n).count_eq α]
  simp only [page,counts,List.count_nil]
  omega

theorem sum [DecidableEq L] (m : net G) (h : field G R p)
    (t : tri G u v w) (d : run G x a b l) (α : L) :
    l.length * (page p u v w).count α + hit α (p (vertex b)) =
      l.length * hit α (p (vertex x)) + 2 * (rim p l).count α +
      (word p x a l).count α + hit α (p (vertex a)) := by
  induction d with
  | nil => simp [rim,word]
  | cons n _ ih =>
    have e := per_page m h t n α
    simp only [rim,List.map_cons,Function.comp_apply,word,counts,List.length_cons,
      Nat.succ_mul] at ih ⊢
    omega

theorem loop [DecidableEq L] (m : net G) (h : field G R p)
    (t : tri G u v w) (d : run G x a a l) (α : L) :
    l.length * (page p u v w).count α =
      l.length * hit α (p (vertex x)) + 2 * (rim p l).count α + (word p x a l).count α :=
  Nat.add_right_cancel (sum m h t d α)

end Xinghan.Joint.GapFan
