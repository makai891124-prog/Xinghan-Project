import ThirteenInnerCarry

/-! K 上恰有两点时分清内侧、外侧与不受控的自由第三点。 -/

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

variable (run : AdRun P Q j p₀ q₀)


include run

theorem AdRun.two_carry (δ : Int) (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (h : CyclicFace fs a b d) (l : P.onBit k a) (r : P.onBit k b) :
    P.carry Q δ j k a b + P.carry Q δ j k b d + P.carry Q δ j k d a =
    P.surplus Q δ j k (a,b,d) + P.surplus Q δ j k (b,d,a) + P.surplus Q δ j k (d,a,b) := by
  obtain ⟨ab,bd,da⟩ := edges_of_cyclic surf h
  have m : P.loosePair a b := ⟨wall.2.2 _ l,wall.2.2 _ r⟩
  have ad := (P.local_mix ab bd da m).1
  have off : ¬P.onBit k d := fun t =>
    Frame.mobile_not_ad (wall.2.2 _ t) (P.frame_good d) ad
  have rev : P.countAD Q δ b a = -P.countAD Q δ a b := Frame.test_skew _ _ _ _ _
  simp only [Panel.carry,Panel.surplus,Panel.flagWeight,Panel.track,Panel.insideCharge,l,r,off]
  rcases P.inside_split j ad with ⟨f,n⟩|⟨g,n⟩|⟨u,v,w,y⟩
  · simp [f,n,Panel.sideStep,Frame.shiftedAD,Panel.onlyA,Panel.countAD]
    omega
  · simp [g,n,rev]
  have := run.free_AD_zero δ ab bd da m w y
  simp [u,v]
  omega

omit run in
theorem Panel.one_carry (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (δ : Int) (wall : P.wallBC j k) (ab : (cut G v).edge a b)
    (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (l : P.onBit k a) (r : ¬P.onBit k b) (t : ¬P.onBit k d) :
    P.carry Q δ j k a b + P.carry Q δ j k b d + P.carry Q δ j k d a =
    P.surplus Q δ j k (a,b,d) + P.surplus Q δ j k (b,d,a) + P.surplus Q δ j k (d,a,b) := by
  have x := P.inward_stable j bd (P.next_wall wall l r ab)
    (P.next_wall wall l t ((cut G v).symm da))
  simp [carry,surplus,flagWeight,track,insideCharge,l,r,t,x]
  omega

end Xinghan.Joint
