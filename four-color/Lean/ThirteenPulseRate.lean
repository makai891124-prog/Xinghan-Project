import ThirteenPulseRead

/-! 四类有向边在同一张表上的通量相加恰为二。 -/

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

noncomputable def StarRun.rate (run : StarRun P Q R j p₀ q₀)
    (fs : List (Face V)) (u : V) (U W : ViewPair → Prop) :=
  Pulse.flux (linkTable fs u) (U ∘ run.front) (W ∘ run.front)

theorem StarRun.Sole.four_rates (h : run.Sole u z) (surf : Surface (cut G v).edge x fs) :
    run.rate fs u atAC atDA + run.rate fs u atAA atDB +
      run.rate fs u atAC atCB + run.rate fs u atCC atDB = 2 := by
  unfold rate Pulse.flux
  rw [←total_add,←total_add,←total_add,←h.local_two surf]
  apply total_on
  intro i k m
  obtain ⟨p,q,r⟩ := edges_of_cyclic surf (mem_table.mp m)
  exact (ViewPair.pulse_curl (h.corner p q r).1 (h.centre (surface_rim surf))).symm

theorem StarRun.Sole.net_triangle (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (f₀ : flow (linkTable fs u) a b ≠ 0) :
    (cut G v).edge u a ∧ (cut G v).edge a b ∧ (cut G v).edge u b ∧
      (run.front a).patch (run.front b) (run.front u) := by
  rcases net_mem f₀ with p|p
  · obtain ⟨e,g,k⟩ := edges_of_cyclic surf (mem_table.mp p)
    exact ⟨e,g,(cut G v).symm k,(h.corner e g k).1⟩
  obtain ⟨e,g,k⟩ := edges_of_cyclic surf (mem_table.mp p)
  exact ⟨(cut G v).symm k,(cut G v).symm g,e,ViewPair.patch_turn (h.corner e g k).1⟩

theorem StarRun.rate_turn (run : StarRun P Q R j p₀ q₀)
    (fs : List (Face V)) (u : V) (U W : ViewPair → Prop) :
    run.rate fs u U W + run.rate fs u W U = 0 :=
  reverse_flux _ _ _

end Xinghan.Joint
