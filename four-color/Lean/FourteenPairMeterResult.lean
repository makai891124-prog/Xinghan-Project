import FourteenPairMeterJoint

/-! 保留任意附加限制。只要仍有沿指定方向的路，这条路上就有一条给出正单位的公共边。 -/

namespace Xinghan.Joint.PairMeter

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

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint.Area (reversed negative)
open Xinghan.Joint.Directed (path)
variable {L M N : V → Prop} {p q : V → Int}
open Xinghan.Joint.StripFlow
variable {K : V → Prop}

variable {R : V → V → Prop}

theorem climb (r : path R a c) (h : p a < p c) :
    ∃ x y, path R a x ∧ R x y ∧ path R y c ∧ p x < p y := by
  induction r with
  | start => omega
  | @step i j e t ih =>
    by_cases k : p i < p j
    · exact ⟨i,j,e,t,.start,k⟩
    obtain ⟨x,y,f,d,g,z⟩ := ih (by omega)
    exact ⟨x,y,f,d,.step g t,z⟩

theorem read_one (m : sheet G v Y fs) (b : banks fs L M)
    (s₁ : arc fs L M x y) (i : N x) (j : K y) : value fs L M N K x y = 1 := by
  have t : marked fs L M x y := ⟨s₁.1,s₁.2.1⟩
  have u : ¬marked fs L M y x := by
    rintro ⟨_,z,f,r⟩
    obtain ⟨w,g,k⟩ := s₁.2.2
    have d := Core.one_third m.wheel m.shortest (rotate (rotate f)) (rotate (rotate g))
    exact b.apart _ k (d ▸ r)
  simp [value,t,u,jump,i,j]

theorem mandatory (m : sheet G v Y fs) (b : banks fs L M)
    (n : banks fs N K) (q : N (Y .q)) (r : N (Y .r)) (s₁ : K (Y .s)) (t : K (Y .t))
    (h : ∀ i j, R i j → arc fs L M i j)
    (f : path R (startAt fs L M Y) (endAt fs L M Y)) :
    ∃ x y, path R (startAt fs L M Y) x ∧ R x y ∧ path R y (endAt fs L M Y) ∧
      N x ∧ K y ∧ value fs L M N K x y = 1 := by
  obtain ⟨p,e⟩ := build m n
  have i := e _ _ (m.wheel.edge .q)
  have j := e _ _ (m.wheel.edge .s)
  have a := e.up (m.wheel.edge .r) r s₁
  change p (Y .r) - p (Y .q) = jump N K (Y .q) (Y .r) at i
  change p (Y .t) - p (Y .s) = jump N K (Y .s) (Y .t) at j
  simp [jump,n.apart _ q,n.apart _ r,show ¬N (Y .s) from fun l => n.apart _ l s₁,
    show ¬N (Y .t) from fun l => n.apart _ l t] at i j
  have k : p (startAt fs L M Y) < p (endAt fs L M Y) := by
    change p (Y .s) - p (Y .r) = 1 at a
    unfold startAt endAt
    split <;> split <;> omega
  obtain ⟨x,y,f,l,w,d⟩ := climb f k
  have z := h _ _ l
  have g := e _ _ (StripFlow.internal m z)
  have u : N x ∧ K y := by unfold jump at g; grind only
  exact ⟨x,y,f,l,w,u.1,u.2,read_one m b z u.1 u.2⟩

end Xinghan.Joint.PairMeter
