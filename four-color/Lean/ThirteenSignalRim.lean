import ThirteenSignalShuttle

/-! 五圈上只有座位 r 在第一步读到 D。这里固定读数，不固定相邻的内部点。 -/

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

open Fifteen
variable {η ρ : Bits G v x l c'} {s t : Prop}

theorem Panel.pulse_rim15 (P : Panel G v x l f c) (h : P.stall σ) (i : Seat) :
    P.pulse15 σ (x i) = (i = r) := by
  have a := valid (pin := lanePin x l) P.proper σ
  have z := Ten.role_rim P.wheel a.1 (Twin.chart_of_same P.chart a.2.1) h 1 (by decide) i
  unfold pulse15 film start
  rw [z]
  cases i <;> apply propext <;> decide

theorem Panel.duo_pin (P : Panel G v x l f c) (σ : Bits G v x l c) (i : Seat) :
    P.duoLow σ (x i) = ((P.frame (x i)).a ∨ (P.frame (x i)).b) := by
  simp only [duoLow,snap,lastPart,P.part_pin,Frame.tint]

def seat15 : Seat → Phase
  | .p => ⟨True,False,True,True,False⟩
  | .q => ⟨False,False,True,True,False⟩
  | .r => ⟨True,True,True,True,True⟩
  | .s => ⟨False,False,False,False,False⟩
  | .t => ⟨True,False,False,False,False⟩

theorem Panel.phase_pin (P : Panel G v x l f c) (h : P.stall σ) (τ : Bits G v x l c)
    (i : Seat) : P.phaseOf σ τ (x i) (i = r) = seat15 i := by
  obtain ⟨u,v,w⟩ := P.pin_banks_of_five h
  have a := P.pin_letter p A (P.chart.read p)
  have b := P.pin_letter q B (P.chart.read q)
  have y := P.pin_letter r A (P.chart.read r)
  have g := P.pin_letter .s C (P.chart.read .s)
  have l := P.pin_letter .t D (P.chart.read .t)
  cases i <;> simp [seat15,phaseOf,duo_pin,a,b,y,g,l,Frame.root,Frame.ad,u,v,w]

def log15 (i : Seat) : Fifteen.Log := ⟨seat15 i,(seat15 i).turn,i = r⟩

theorem Shuttle.rim (W : Shuttle P Q) (ok : W.blocked) (i : Seat) :
    W.log (x i) = log15 i := by
  unfold log
  rw [P.pulse_rim15 ok.1,P.pulse_rim15 ok.2.2,
    Q.pulse_rim15 ok.2.1,P.phase_pin ok.1,
    Q.phase_pin ok.2.1]
  rfl

end Xinghan.Joint
