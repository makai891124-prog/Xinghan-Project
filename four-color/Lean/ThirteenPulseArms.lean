import ThirteenPulsePath

/-! 指定一个接触点，能够在它处或相邻处找到通向两个不同同位邻点的分叉。 -/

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

def Panel.twoArms (P : Panel G v x l f c) (j : K G v x l c) (u : V) :=
  ∃ z a, z ≠ u ∧ a ≠ u ∧ a ≠ z ∧ P.onBit j z ∧ P.onBit j a ∧
    (cut G v).edge u z ∧ ((cut G v).edge u a ∨ (cut G v).edge z a)

include run in
theorem StarRun.extend (surf : Surface (cut G v).edge x fs) (t : P.tightRows)
    (lost : P.bothLost) (fill : TriangleSpan (cut G v).edge)
    (p : P.onBit j u) (q : P.onBit j z) (ne : u ≠ z) : P.twoArms j u := by
  obtain ⟨_,b,rfl,n,_,on,e⟩ := P.bit_escape (A₀ := fun a => a = u) p q rfl (Ne.symm ne)
  obtain ⟨a,g,k,v₀,f₀⟩ := run.find_third surf t lost fill p on (Ne.symm n)
  exact ⟨b,a,n,k,v₀,on,g,e,f₀⟩

theorem StarRun.arms (run : StarRun P Q R j p₀ q₀)
    (surf : Surface (cut G v).edge x fs) (t : P.tightRows)
    (lost : P.bothLost) (fill : TriangleSpan (cut G v).edge) :
    (∀ u, P.onBit j u → P.twoArms j u) ∧
    ∃ u z, run.beating u ∧ run.flip.beating z ∧ u ≠ z ∧
      ∃ a, P.onBit j a ∧ a ≠ u ∧ a ≠ z ∧ ((cut G v).edge u a ∨ (cut G v).edge z a) := by
  obtain ⟨a,m⟩ := run.locate_beat (surface_rim surf)
  obtain ⟨b,n⟩ := run.flip.locate_beat (surface_rim surf)
  have ne : a ≠ b := fun e => run.blue_exclusive m.1 (e.symm ▸ n.1)
  refine ⟨?_,a,b,m,n,ne,run.find_third surf t lost fill m.1.1 n.1.1 ne⟩
  intro i h
  by_cases k : i = a
  · exact run.extend surf t lost fill h n.1.1 (k ▸ ne)
  exact run.extend surf t lost fill h m.1.1 k

theorem StarRun.half_arms (run : StarRun P Q R j p₀ q₀)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge)
    (full : Full (cut G v).edge (lanePin x l) c S) (big : 2 * P.space.length = S.length) :
    ∀ u, P.onBit j u → P.twoArms j u := by
  have rim := surface_rim surf
  exact (run.arms surf (P.half_forest run.bad rim fill full big)
    (P.both_lost run.bad rim full big) fill).1

end Xinghan.Joint
