import ThirteenTranslateLap

/-! 固定同一条轨道。相隔五步的两次十步回返恰好给出旧证明中相邻两次回返。 -/

namespace Xinghan.Joint.Translate

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Completion (tones separate scene)
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.Shadow (Ink Seat Chart)
open Xinghan.Fixed (pos lanePin Good Wheel)
open Xinghan.BitFiber
open Xinghan.Flux (Surface)
variable {Y Z : Seat → V} {α β γ δ η θ ι : V → Color} {ts : List (Face V)} {o : Seat}
open Xinghan.Joint.Relay
open Xinghan.Joint.Completion (real_difference differ)
variable {p : Panel G v Y l tones α} {q : Panel G v Y l tones β}
variable {bad : ¬DoubleUse G v}

open Xinghan.Joint.Views (copy_inside copy_keeps)
open Xinghan.Joint.Windows (film role stillD stillMask incompatible)
variable {n : Nat}

open Xinghan.Joint.Flights
open Xinghan.Joint.Fourteen (Signal Tail Line Read gap off weight)
variable {X : Nat → V → Color}

open Xinghan.Joint.WindowTen (same run exchange first_ten)

open Xinghan.Fixed (Block move paletteAt turn run5 back5)
open Xinghan.Joint.Overlaps (returned along)
variable {ξ : Color → Color} {ρ : Ink → Color}

theorem send_ten (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v) (m : p.legal β) :
    p.send (p.send β) = fly G v l Y β 10 := by
  rw [send_lap p bad m,send_lap p bad (lap_legal p bad m)]
  exact (more_steps G v l Y β 5).symm

theorem bounce_iff (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v) (m : p.legal β) :
    p.bounces β ↔ returned (fly G v l Y β) l 0 := by
  rw [Panel.bounces,send_ten p bad m]
  constructor
  · intro h i _
    exact congrFun h.symm i
  intro h
  funext i
  by_cases k : i ∈ l
  · exact (h i k).symm
  exact congrArg Prod.fst (fly_fixed G v Y β k 10)

theorem five_base (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (r : returned (fly G v l Y α) l 0) :
    ¬ returned (fly G v l Y α) l 5 := by
  intro h
  have a : p.legal α := ⟨p.proper,fun _ _ => rfl⟩
  have f := p.stuck bad a.1 a.2
  have b := p.five_legal a f
  have g := p.stuck bad b.1 b.2
  have c := p.five_legal b g
  apply p.blocked_pair (surface_rim m) a f g (p.stuck bad c.1 c.2) ((bounce_iff p bad a).mpr r)
  rw [bounce_iff p bad b,send_lap p bad a]
  intro i k
  rw [← more_steps,← more_steps]
  exact h i k

end Xinghan.Joint.Translate
