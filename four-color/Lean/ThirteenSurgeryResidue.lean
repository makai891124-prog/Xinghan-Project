import ThirteenSurgeryUnique

/-! 从任何非零余量恢复一个真正承载非零量的中心，排除只看接触而不看净量的歧义。 -/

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

open Xinghan.Joint.Shore Pulse Surgery

variable {k : Bool} {M : V → Prop}

theorem Panel.live_point (P : Panel G v x l f c)
    (p : ¬P.onBit j a) (q : ¬P.onBit j b)
    (r : flow (belt fs (P.onBit j) M) a b < 0) :
    ∃ w, P.onBit j w ∧ M w ∧ flow (linkTable fs w) a b < 0 := by
  unfold flow at r
  obtain ⟨w,h,t,g⟩ := pick_point l (fun _ on _ => P.bit_inside on) r
  exact ⟨w,h,t,(point_flow fs h p q) ▸ g⟩

theorem Panel.live_sum (P : Panel G v x l f c)
    (m : flux (belt fs (P.onBit j) M) (P.bank j σ k a) (P.bank j σ k b) ≠ 0) :
    ∃ w d e, P.onBit j w ∧ M w ∧ P.bank j σ k a d ∧ P.bank j σ k b e ∧
      flow (linkTable fs w) d e ≠ 0 := by
  rcases Int.lt_or_gt_of_ne m with g|g
  · obtain ⟨d,e,p,q,h⟩ := take_neg g
    obtain ⟨w,i,t,r⟩ := P.live_point p.ends.1 q.ends.1 h
    exact ⟨w,d,e,i,t,p,q,Int.ne_of_lt r⟩
  obtain ⟨d,e,p,q,h⟩ := take_pos g
  have := flow_skew (belt fs (P.onBit j) M) e d
  obtain ⟨w,i,t,r⟩ := P.live_point (fs := fs) (M := M) q.ends.1 p.ends.1 (by omega)
  have := flow_skew (linkTable fs w) d e
  exact ⟨w,d,e,i,t,p,q,by omega⟩

theorem Panel.zero_rest (P : Panel G v x l f c)
    (mini : Surgery.minimum (cut G v) x fs) (out : P.outBC j) (on : P.onBit j u)
    (m : ¬P.onBit j a) (n : ¬P.onBit j b) (p : flow (linkTable fs u) a b ≠ 0)
    (one : P.counter j σ k u a b z d e) (q : flow (linkTable fs z) d e ≠ 0) :
    flux (belt fs (P.onBit j) (fun i => i ≠ u ∧ i ≠ z))
      (P.bank j σ k a) (P.bank j σ k b) = 0 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨w,a',b',h,⟨wu,wz⟩,l,r,f⟩ := P.live_sum no
  obtain ⟨wa,wb,_⟩ := real_corner mini.1 f
  exact wz (P.active_unique mini out on m n p one q ⟨h,wu.symm,wa,wb,l,r⟩ f).symm
end Xinghan.Joint
