import ThirteenInnerUnique

/-! 用同一份中间实现检查两个第三点。初值的 B、C 关系在整个 k 上一起保留或一起颠倒。 -/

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


variable {k : K G v x l c} {y : Joined V} {ts : List (Joined V)}

variable {m : K G v x l c'} {β γ : Bool}


theorem Panel.bc_opposite_bits (P : Panel G v x l f c)
    (s : P.onBit k a) (t : P.onBit k b) (ha : (P.frame a).bc) (hb : (P.frame b).bc)
    (ne : P.markB a ≠ P.markB b) (σ : Bits G v x l c) :
    P.start σ a = f B ↔ P.start σ b ≠ f B := by
  let δ : Bits G v x l c := fun _ => false
  have h : (P.start δ a = f B) ↔ (P.start δ b ≠ f B) := by
    change unitOf (P.start δ a = f B) ≠ unitOf (P.start δ b = f B) at ne
    unfold unitOf at ne
    grind only
  have l := P.bc_two (P.frame_bc.mp ha) δ
  have r := P.bc_two (P.frame_bc.mp hb) δ
  have u := P.bc_two (P.frame_bc.mp ha) σ
  have v := P.bc_two (P.frame_bc.mp hb) σ
  have a' := (P.at_tag s σ δ).trans (P.at_tag t σ δ).symm
  grind only

def AdRun.parityAt (run : AdRun P Q j p₀ q₀) (η : Bits G v x l c') (d : V) :=
  (P.start (run.ι η) d = f A ↔ Q.start η d = f C)

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.read_parity (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (h : P.innerFace Q j k fs a b d) (η : Bits G v x l c') :
    run.parityAt η d ↔ P.start (run.ι η) a = f B := by
  have gate := run.inside_gate wall surf h
  have neq := run.site_flip wall surf h.2.1 η
  have bc := Q.bc_two (Q.frame_bc.mp (show (Q.frame d).bc from .inl gate.1.1)) η
  have k : f B ≠ f C := fun e => nomatch P.chart.separate e
  have l : f A ≠ f D := fun e => nomatch P.chart.separate e
  unfold parityAt
  rcases run.signal_cases wall surf h with ⟨m,n,o⟩|⟨m,n,o⟩ <;>
    specialize m η <;> specialize n η <;> specialize o η <;> grind only

theorem AdRun.opposite_readings (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (one : P.innerFace Q j k fs a b d) (two : P.innerFace Q j k fs u z w)
    (ne : P.markB a ≠ P.markB u) (η : Bits G v x l c') :
    run.parityAt η d ↔ ¬run.parityAt η w := by
  rw [run.read_parity wall surf one,run.read_parity wall surf two]
  exact P.bc_opposite_bits one.2.1 two.2.1 (.inl (wall.2.2 _ one.2.1).1)
    (.inl (wall.2.2 _ two.2.1).1) ne _
end Xinghan.Joint
