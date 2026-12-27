import ThirteenCoreFour

/-! 活动对边至多一条能在五圈上。每条内边都真正接触另一个 BC 分量。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core

variable {k k' : Bool} {U W Z T : Face V}

theorem Panel.edgePort.side (mini : Surgery.minimum (cut G v) x fs)
    (out : P.outBC j) (p₀ : P.edgePort j fs U) (m : outer x U.2.1 U.2.2) :
    U.2 = (x t,x p) := by
  obtain ⟨ua,_,bu⟩ := read_cyclic mini.1 p₀.2.2.2
  have l := P.avoid_middle out p₀.1 ua
  have r₀ := P.avoid_middle out p₀.1 ((cut G v).symm bu)
  have g := corner.of_face mini.1 p₀.2.2.2
  rcases m with v₀|v₀
  · simp only [border,List.mem_cons,Prod.mk.injEq,List.not_mem_nil] at v₀
    apply Prod.ext <;> grind only
  have := rim_value P.wheel mini v₀ g.flip
  rw [charge.neg,positive_face P.wheel mini p₀.2.2.2] at this
  omega

def Panel.acrossBC (P : Panel G v x l f c) (j : K G v x l c)
    (fs : List (Face V)) (U : Face V) :=
  ∃ z, (P.frame z).bc ∧ ¬P.onBit j z ∧ CyclicFace fs z U.2.2 U.2.1

theorem Panel.moves.away (mini : Surgery.minimum (cut G v) x fs)
    (out : P.outBC j) (h : P.moves j fs U) (n : ¬outer x U.2.1 U.2.2) :
    P.acrossBC j fs U := by
  obtain ⟨z,_,r⟩ := opposite_third P.wheel mini h.1.2.2.2 n
  refine ⟨z,?_,fun z₀ => h.2 (h.1.back_fixed mini z₀ r),r⟩
  obtain ⟨ua,ab,bu⟩ := read_cyclic mini.1 h.1.2.2.2
  obtain ⟨zb,_,az⟩ := read_cyclic mini.1 r
  apply P.frame_bc.mpr
  apply Classical.byContradiction
  intro no
  let σ : Bits G v x l c := fun _ => false
  have f₀ := P.ad_two (P.frame_ad.mp ((P.adjacent_row out h.1.1 ua).resolve_left h.1.2.1).1) σ
  have f₁ := P.ad_two (P.frame_ad.mp
    ((P.adjacent_row out h.1.1 ((cut G v).symm bu)).resolve_left h.1.2.2.1).1) σ
  have f₂ := P.ad_two no σ
  have good := (valid (pin := lanePin x l) P.proper σ).1
  have p : P.start σ U.2.1 ≠ P.start σ U.2.2 := good _ _ ab
  have q : P.start σ z ≠ P.start σ U.2.2 := good _ _ zb
  have e : P.start σ U.2.1 ≠ P.start σ z := good _ _ az
  grind only
end Xinghan.Joint
