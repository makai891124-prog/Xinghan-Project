import ThirteenPulseTape

/-! 一端的两次观测可有各自的行号。记录是否至少有一次能读到 A。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {θ : Bool}


open Crossing Ordered Xinghan.Joint.Stream
variable {S : List (V → Color)}

variable {i₀ : Bool} {L₀ R₀ : List V}

variable {δ : Bits G v x l c} {η : Bits G v x l c'} {ξ : Bits G v x l c''}
variable {run : StarRun P Q R j p₀ q₀}

open Pulse

open ViewPair (atAC atDB atAA atDA atCB atCC atCA)

def StarRun.firstAt (run : StarRun P Q R j p₀ q₀) (z : V) (r : Bool) :=
  ∃ η, P.history (run.ι η) z 1 = oneColor r

def StarRun.lastAt (run : StarRun P Q R j p₀ q₀) (z : V) (s : Bool) :=
  ∃ η, P.history (run.ι η) z 7 = lastColor s

def StarRun.hasA (run : StarRun P Q R j p₀ q₀) (z : V) :=
  run.firstAt z true ∨ run.lastAt z true

theorem StarRun.Sole.first_values (h : run.Sole u z) (η : Bits G v x l c') :
    P.history (run.ι η) z 1 = A ∨ P.history (run.ι η) z 1 = D := by
  obtain ⟨a,p,_⟩ := h.tape h.edge η
  have v := (a.2.2.1 h.cyan).1
  have t := p.1
  have := Ink.options (P.history (run.ι η) z 1)
  unfold Ten.Follows at t
  grind only

theorem StarRun.Sole.last_values (h : run.Sole u z) (rim : RimLaw (cut G v).edge x)
    (η : Bits G v x l c') :
    P.history (run.ι η) z 7 = A ∨ P.history (run.ι η) z 7 = B := by
  obtain ⟨a,b⟩ := h.seven_other rim η
  rw [a,b]
  exact or_comm.mp (Classical.em _)

theorem StarRun.Sole.first_else (h : run.Sole u z) (k : ¬run.firstAt z true)
    (η : Bits G v x l c') : P.history (run.ι η) z 1 = D :=
  (h.first_values η).resolve_left fun m => k ⟨η,m⟩

theorem StarRun.Sole.last_else (h : run.Sole u z) (rim : RimLaw (cut G v).edge x)
    (k : ¬run.lastAt z true) (η : Bits G v x l c') : P.history (run.ι η) z 7 = B :=
  (h.last_values rim η).resolve_left fun m => k ⟨η,m⟩

theorem StarRun.first_seen {r : Bool} (p : run.firstHit u z a r) : run.firstAt z r := by
  obtain ⟨_,η,_,v⟩ := p
  exact ⟨η,v⟩

theorem StarRun.last_seen {s : Bool} (p : run.lastHit u z a s) : run.lastAt z s := by
  obtain ⟨_,η,_,v⟩ := p
  exact ⟨η,v⟩

end Xinghan.Joint
