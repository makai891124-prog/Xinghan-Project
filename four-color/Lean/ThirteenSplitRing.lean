import ThirteenSplitOptions

/-! 从六圈上隔点取出的三点在所有行中恰好构成一批。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon Split

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.ring_triad (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (o : P.outBC j)
    (six : ∀ σ, P.activeSix j fs σ)
    (small : Hexagon.small (Interface.trace fs (P.onBit j)))
    (ring : Hexagon.ring (Interface.trace fs (P.onBit j)) a b d e z u) :
    P.triadSet j fs a d z := by
  intro σ
  have q := (six σ).net false mini o small
  let i := P.axis σ false a
  refine ⟨i,?_⟩
  have iff (x : V) : P.bloc j fs σ i x ↔
      P.liveGate j fs x ∧ P.axis σ false x = i := by
    constructor
    · exact fun m => ⟨m.1,P.axis_outer σ false i m.2⟩
    rintro ⟨m,e⟩
    exact ⟨m,by rw [←e]; exact (m.gate mini o).1.outer o σ false⟩
  obtain ⟨n,p₁,p₂,p₃,p₄,p₅,p₆⟩ := ring
  have pa : P.liveGate j fs a := ⟨_,Int.ne_of_gt p₁⟩
  have pd : P.liveGate j fs d := ⟨_,Int.ne_of_gt p₃⟩
  have pz : P.liveGate j fs z := ⟨_,Int.ne_of_gt p₅⟩
  have ad := q.two p₁ p₂
  have dz := q.two p₃ p₄
  have k : [a,d,z].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at n ⊢
    grind only
  intro y
  rw [iff]
  unfold i
  constructor
  · rintro ⟨h,g⟩
    suffices m : y ∈ [a,d,z] by simpa using m
    apply q.exhaust rfl k h
    intro x p
    simp only [List.mem_cons,List.not_mem_nil] at p
    change P.liveGate j fs x ∧ P.axis σ false x = P.axis σ false y
    grind only
  grind only

end Xinghan.Joint
