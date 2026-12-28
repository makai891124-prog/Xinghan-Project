import FourteenSectionPlaneLift

/-! 在一个固定平面内，把每一层都能摆出的点组叠在一起。 -/

namespace Xinghan.Joint.SectionPlane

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

open Xinghan.Joint.Gauge (parity)
variable {α β γ δ ι κ : Int} {q r n : Nat} {c₁ c₂ : Color}
open Xinghan.Joint.Lattice (Point norm drop push read tetra origin level peel plots)
variable {P Q : Point} {D E : List Bool}
open Xinghan.Joint.Scales (Names admissible width uses)
variable {N A B H₁ : Point}

variable {L : Type}

def set (N : Point) (f : L → Point) :=
  (∀ i, prod N (f i) = 0) ∧ ∀ a b, a ≠ b → norm (f a) (f b) % 4 = 2

theorem two (m : normal N) : ∃ f : Bool → Point, set N f := by
  obtain ⟨A,h⟩ := axis m
  obtain ⟨P,t,k⟩ := direction N
  have z : prod N origin % 2 = 0 := by rw [origin_zero]; rfl
  have e := (preserve h k z).trans t
  have e' : norm (lift N A origin) (lift N A P) % 4 = 2 := by
    rw [preserve h z k,show norm origin P = norm P origin by unfold norm Lattice.sq; grind only,t]
  refine ⟨fun b => lift N A (if b then P else origin),fun i => inside _ _ _,?_⟩
  intro a b n
  cases a <;> cases b
  · exact False.elim (n rfl)
  · exact e'
  · exact e
  exact False.elim (n rfl)

theorem four (k : all_odd N) : ∃ f : Color → Point, set N f := by
  obtain ⟨A,h⟩ := axis (N:=N) (.inl k.1)
  refine ⟨fun c => lift N A (tetra c),fun _ => inside _ _ _,fun a b e => ?_⟩
  rw [preserve h (tetra_low k a) (tetra_low k b),Lattice.unit e]
  rfl

def pack (f : L → Point) : (d : List Bool) → (Fin (width d) → L) → Point
  | [],_ => origin
  | false::d,x => push origin (pack f d x)
  | true::d,x => push (f (x (0 : Fin (width d+1)))) (pack f d (fun i => x i.succ))

theorem stays {f : L → Point} (h : set N f) (D : List Bool) (x : Fin (width D) → L) :
    prod N (pack f D x) = 0 := by
  induction D with
  | nil => exact origin_zero _
  | cons b d ih =>
    cases b
    · exact keep (origin_zero N) (ih x)
    exact keep (h.1 _) (ih _)

theorem builds {f : L → Point} (h : set N f) (D : List Bool)
    {x y : Fin (width D) → L} (e : x ≠ y) :
    admissible D (norm (pack f D x) (pack f D y)) := by
  induction D with
  | nil => exact False.elim (e (funext fun i => Fin.elim0 i))
  | cons b D ih =>
    cases b with
    | false =>
      rw [pack,pack,Lattice.magnify]
      exact Scales.next _ (ih e)
    | true =>
      rw [pack,pack]
      by_cases k : x (0 : Fin (width D+1)) = y (0 : Fin (width D+1))
      · rw [k,Lattice.magnify]
        apply Scales.next
        apply ih
        intro q
        apply e
        funext i
        change Fin (width D+1) at i
        cases i using Fin.cases with
        | zero => exact k
        | succ j => exact congrFun q j
      apply Scales.head
      rw [Lattice.independent]
      exact h.2 _ _ k

end Xinghan.Joint.SectionPlane
