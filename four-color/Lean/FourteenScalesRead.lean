import FourteenLatticeResult

/-! 掩码从低到高指明哪些二进制层可以作为区分边的第一层。 -/

namespace Xinghan.Joint.Scales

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

def width : List Bool → Nat
  | [] => 0
  | false::d => width d
  | true::d => width d + 1

abbrev Names (d : List Bool) := Fin (width d) → Color

def selected : List Bool → Nat → Prop
  | [], _ => False
  | b::_, 0 => b = true
  | _::d, n+1 => selected d n

def admissible (D : List Bool) (a : Int) := ∃ n, selected D n ∧ level n a

theorem number (D : List Bool) : width D = D.count true := by
  induction D with
  | nil => rfl
  | cons b D ih => cases b <;> simp [width,ih]

theorem head (h : α % 4 = 2) : admissible (true::D) α := ⟨0,rfl,Lattice.base.mpr h⟩

theorem next (b : Bool) (h : admissible D α) : admissible (b::D) (4*α) := by
  obtain ⟨n,u,k⟩ := h
  exact ⟨n+1,u,Lattice.above k⟩

theorem peel_off {b : Bool} (h : admissible (b::D) (norm P Q)) :
    (b = true ∧ norm P Q % 4 = 2) ∨ admissible D (norm (drop P) (drop Q)) := by
  obtain ⟨n,k,t⟩ := h
  cases n with
  | zero => exact .inl ⟨k,Lattice.base.mp t⟩
  | succ n => exact .inr ⟨n,k,Lattice.descend t⟩

def decode : (d : List Bool) → Point → Names d
  | [], _ => Fin.elim0
  | false::d, P => decode d (drop P)
  | true::d, P => Fin.cases (motive:=fun _ => Color) (read P) (decode d (drop P))

theorem separate (h : admissible D (norm P Q)) : decode D P ≠ decode D Q := by
  induction D generalizing P Q with
  | nil =>
    obtain ⟨n,k,_⟩ := h
    cases n <;> contradiction
  | cons b D ih =>
    intro e
    rcases peel_off h with ⟨rfl,k⟩|t
    · exact Lattice.separate k (congrFun e (0 : Fin (width D+1)))
    apply ih t
    cases b with
    | false => exact e
    | true => exact funext fun i => congrFun e i.succ

end Xinghan.Joint.Scales
