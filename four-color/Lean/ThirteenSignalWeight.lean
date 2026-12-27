import ThirteenSignalRim
import ThirteenSignalMark

/-! 在五圈上只用五个固定读数，在五条有向边中得到两个净正单位。 -/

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

noncomputable def Fifteen.Log.index (x y : Fifteen.Log) : Int :=
  unitOf (x.mark y) - unitOf (y.mark x)

theorem Fifteen.Log.reverse_index (x y : Fifteen.Log) : x.index y = - y.index x := by
  unfold index
  omega

noncomputable def Shuttle.weight (W : Shuttle P Q) (a b : V) : Int :=
  (W.log a).index (W.log b)

set_option maxHeartbeats 950000 in
theorem Shuttle.rim_weight (W : Shuttle P Q) (ok : W.blocked) :
    lineSum W.weight (border x) = 2 := by
  simp [lineSum,border,weight,W.rim ok,log15,seat15,Log.index,unitOf,
    Log.mark,Log.forward,Log.alpha,Log.barAlpha,Log.beta,Log.barBeta,
    Log.gamma,Log.barGamma,Phase.turn,Log.rev]

end Xinghan.Joint
