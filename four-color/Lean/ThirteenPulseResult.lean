import ThirteenPulseArms

/-! 三块反设中的 BC 控制位至少有三个物理点。任一行的接触面数没有上限假设。 -/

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

def Panel.extendedBC (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (fs : List (Face V)) :=
  P.onlyBC Q R fs ∧ P.tightRows ∧ P.bothLost ∧
  ∃ (j : K G v x l c) (b d : Bool) (run : StarRun P Q R j b d),
    P.outBC j ∧ P.allFlip j ∧
    (∀ σ, (P.leads Q σ ↔ σ j = b) ∧ (P.leads R σ ↔ σ j ≠ b) ∧
      (P.comes Q σ ↔ σ j = d) ∧ (P.comes R σ ↔ σ j ≠ d)) ∧
    (∀ u, P.onBit j u → P.twoArms j u) ∧
    ∃ u z, run.beating u ∧ run.flip.beating z ∧ u ≠ z ∧
      ∃ a, P.onBit j a ∧ a ≠ u ∧ a ≠ z ∧ ((cut G v).edge u a ∨ (cut G v).edge z a)

theorem Trio.extend_BC (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge)
    (k : P.onlyBC Q R fs) : P.extendedBC Q R fs := by
  have t := h.epoch_forest bad (surface_rim surf) fill k
  have lost := h.both_lost bad (surface_rim surf) k.1
  refine ⟨k,t,lost,?_⟩
  obtain ⟨_,_,_,_,_,j,b,d,_,_,_,out,flip,_,spec,_,_,_,_,run,_⟩ := k
  exact ⟨j,b,d,run,out,flip,spec,run.arms surf t lost fill⟩

theorem Trio.three_extended (h : Trio P Q R) (bad : ¬DoubleUse G v)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge) :
    P.extendedBC Q R fs ∨ Q.extendedBC R P fs ∨ R.extendedBC P Q fs := by
  rcases h.three_BC bad surf fill with k|k|k
  · exact .inl (h.extend_BC bad surf fill k)
  · exact .inr (.inl (h.rot.extend_BC bad surf fill k))
  exact .inr (.inr (h.rot.rot.extend_BC bad surf fill k))

def Panel.smallBC (P : Panel G v x l f c) :=
  ∀ j, P.outBC j → P.allFlip j → ∃ a b, ∀ d, P.onBit j d → d = a ∨ d = b

theorem Panel.no_small_BC (k : P.extendedBC Q R fs) (m : P.smallBC) : False := by
  obtain ⟨_,_,_,j,_,_,run,out,flip,_,_,u,z,p,q,n,d,r,v,w,_⟩ := k
  obtain ⟨a,b,f₀⟩ := m j out flip
  have := f₀ u p.1.1
  have := f₀ z q.1.1
  have := f₀ d r
  grind only

theorem Trio.small_BC_double (h : Trio P Q R) (surf : Surface (cut G v).edge x fs)
    (fill : TriangleSpan (cut G v).edge) (m : P.smallBC) (n : Q.smallBC)
    (k : R.smallBC) : DoubleUse G v := by
  apply Classical.byContradiction
  intro bad
  rcases h.three_extended bad surf fill with e|e|e
  · exact Panel.no_small_BC e m
  · exact Panel.no_small_BC e n
  exact Panel.no_small_BC e k

end Xinghan.Joint
