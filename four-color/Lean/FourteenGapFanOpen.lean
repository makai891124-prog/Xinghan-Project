import FourteenGapFanFive

/-! 开口的一段中，逐个符号读奇偶。两端的合并或分裂由整段空位共同决定。 -/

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

theorem interval [DecidableEq L] (m : net G) (h : faithful G R p)
    (t : tri G u v w) (d : run G x a b l)
    (k : α ∈ page p u v w) (e : p (vertex x) ≠ α) :
    (l.length + hit α (p (vertex b))) % 2 =
      ((word p x a l).count α + hit α (p (vertex a))) % 2 := by
  have j := sum m h.1 t d α
  have u : hit α (p (vertex x)) = 0 := ite_eq_right e
  rw [(h.2 _ _ _ t).count,ite_eq_left k,Nat.mul_one,u,Nat.mul_zero] at j
  omega

theorem transfer [DecidableEq L] (m : net G) (h : faithful G R p)
    (t : tri G u v w) (d : run G x a b l) (k : α ∈ page p u v w)
    (e : p (vertex x) ≠ α) (r : α ∉ word p x a l) :
    (p (vertex a) = α ↔ p (vertex b) = α) ↔ l.length % 2 = 0 := by
  have j := interval m h t d k e
  rw [List.count_eq_zero_of_not_mem r] at j
  unfold hit at j
  split at j <;> split at j <;> grind only

theorem one (m : net G) (h : faithful G R p)
    (t : tri G x y a) (d : run G x a b l)
    (e : p (gap x y a) = α) (r : α ∉ word p x a l) :
    p (vertex b) ≠ α ↔ l.length % 2 = 0 := by
  obtain ⟨u,_,j⟩ := Reading.safe h _ _ _ t
  rw [e] at u j
  have k := transfer m h t d (by simp [page,e]) u r
  simpa [j] using k

theorem back (m : net G) (h : faithful G R p)
    (f : tri G x b z) (d : run G x a b l)
    (e : p (gap x b z) = α) (r : α ∉ word p x a l) :
    p (vertex a) ≠ α ↔ l.length % 2 = 0 := by
  obtain ⟨u,j,_⟩ := Reading.safe h _ _ _ f
  rw [e] at u j
  have k := transfer m h f d (by simp [page,e]) u r
  simpa [j] using k

end Xinghan.Joint.GapFan
