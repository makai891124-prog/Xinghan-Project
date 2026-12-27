import ThirteenPathHit

/-! 奇数净量属于连接两个内表点的开路，允许任意折返。 -/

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

variable {run : AdRun P Q j p₀ q₀} (line : AdLine run k m)
variable {η ρ : Bits G v x l c'}

variable {es : List (Edge V)}

def Panel.transit (P : Panel G v x l f c) (Q : Panel G v x l f c') (m : K G v x l c')
    (es : List (Edge V)) (X Y : Frame → Prop) :=
  ∃ u z, alongside es u z ∧ P.corridor Q m u z ∧ X (P.frame u) ∧ Y (P.frame z)

def Panel.oddCuts (P : Panel G v x l f c) (es : List (Edge V)) :=
  ∃ n : Int, n % 2 = 1 ∧ 5*n.natAbs ≤ es.length ∧ lineSum (ringStep P.rungs) es = 5*n ∧
    ∀ k : Int, 0 ≤ k → k < 5 → lineSum (ringCut P.rungs k) es = n

include line

theorem AdLine.odd_cuts (surf : Surface (cut G v).edge x fs) (eq : p₀ = q₀)
    (one : P.innerFace Q j k fs a b d) (two : P.innerFace Q j k fs u z w)
    (ne : P.markB a ≠ P.markB u) (t : Travel (P.corridor Q m) d w es) :
    P.oddCuts es := by
  let η : Bits G v x l c' := fun _ => false
  have h : FiveWalk (P.corridor Q m) P.rungs (run.signAt η) :=
    ⟨fun a => (P.frame a).rung_range,fun _ _ => line.move eq η⟩
  have i := Frame.rung_root (P.frame_good _) (run.inner_pin line.wall surf one eq)
  have j := Frame.rung_root (P.frame_good _) (run.inner_pin line.wall surf two eq)
  have e := run.opposite_readings line.wall surf one two ne η
  apply h.odd t (i.trans j.symm)
  simp only [AdRun.signAt,i,j,ite_true,OneTick,unitOf]
  grind only

theorem AdLine.passages (t : Travel (P.corridor Q m) d w es) (odd : P.oddCuts es) :
    P.transit Q m es Frame.la Frame.ld ∧ P.transit Q m es Frame.ld Frame.lb ∧
    P.transit Q m es Frame.lc Frame.la := by
  obtain ⟨n,h,_,_,all⟩ := odd
  have y (k : Int) (l : 0 ≤ k) (r : k < 5) := t.ring_edge Panel.corridor_rev P.rungs k
    (by rw [all k l r]; omega)
  obtain ⟨u,v,m,e,l,r⟩ := y 0 (by omega) (by omega)
  obtain ⟨a,b,p,q,s,j⟩ := y 1 (by omega) (by omega)
  obtain ⟨c,d,g,f,x,z⟩ := y 4 (by omega) (by omega)
  exact ⟨⟨_,_,m,e,P.rung_zero l,P.rung_one r⟩,⟨_,_,p,q,P.rung_one s,line.rung_B q s j⟩,
    ⟨_,_,g,f,P.rung_four x,P.rung_zero z⟩⟩

end Xinghan.Joint
