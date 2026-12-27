import TwelveRise
import TwelveFirst
import TwelveStable

/-! 先在整数高度上选定两次上穿，再读出同一批顶点在相反起点的状态。 -/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

open Xinghan.ReturnOrder (Frozen)
variable {ρ : Bits G v x l c}


theorem Setup.ordered_stable (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (go' : P.out τ i ≠ τ i) (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (diff : σ i ≠ τ i) (nz : P.innerSum fs σ i true ≠ 0) :
    ∃ o es u a b y z w, P.coilLevel σ o = 0 ∧ Travel (P.innerStep fs σ i) o o es ∧
      (es.map Prod.fst).Nodup ∧ 0 < lineSum (P.debt σ true) es ∧ 10 ≤ es.length ∧
      P.bothBlocks fs σ i es u a b y z w ∧
      P.half σ a = P.half τ a ∧ P.half σ y = P.half τ y ∧
      P.half σ z = P.half τ z ∧ P.half σ w = P.half τ w ∧
      P.coilLevel τ y = 2 ∧ P.coilLevel τ z = 3 ∧ P.coilLevel τ w = 4 ∧
      ∃ p q r, es = p ++ (u,a) :: (a,b) :: (q ++ (y,z) :: (z,w) :: r) ∧
        Travel (P.innerStep fs σ i) o u p ∧ Travel (P.innerStep fs σ i) b y q ∧
        Travel (P.innerStep fs σ i) w o r ∧
        lineSum (P.debt σ true) r = lineSum (P.debt σ true) es := by
  obtain ⟨o,es,oz,path,nd,pos,len⟩ := P.positive_origin hs surface go nz
  obtain ⟨p,u,a,b,t,split,tp,eu,eb,tail,l1,l2,l3,v1,su⟩ :=
    P.first_rise hs surface go (fun d => P.half σ d = P.half τ d)
      (fun e k l => P.stable_01 hs ht surface go go' same same' diff e k l)
      (fun e k l => P.stable_12 hs ht surface go go' same same' diff e k l)
      path 0 (by omega) (by omega)
  obtain ⟨q,y,z,w,r,split',tq,ey,ew,tr,l7,l8,l9,v2,sy⟩ :=
    P.stable_rise hs surface go (fun d => P.half σ d = P.half τ d)
      (fun e k l => P.stable_56 hs ht surface go go' same same' diff e k l)
      (fun e k l => P.stable_67 hs ht surface go go' same same' diff e k l)
      (fun e k l => P.stable_78 hs ht surface go go' same same' diff e k l)
      tail 0 (by omega) (by omega)
  have order : es = p ++ (u,a) :: (a,b) :: (q ++ (y,z) :: (z,w) :: r) := by rw [split,split']
  have sa := (P.stable_12 hs ht surface go go' same same' diff eu l1 l2).mp su
  have sz := (P.stable_78 hs ht surface go go' same same' diff ey l7 l8).mp sy
  obtain ⟨dy,_,dw,_⟩ := P.split_seven_nine hs surface go (P.step_back ey) ew l7 l8 l9
  obtain ⟨dw',fw,alt⟩ := P.swap_seven_nine hs ht surface go go' diff (P.step_back ey) ew l7 l8 l9
  have ⟨_,_,fy,fz⟩ := alt.resolve_right fun h => nomatch P.chart.separate
    (dy.symm.trans (sy.trans h.1))
  refine ⟨o,es,u,a,b,y,z,w,oz,path,nd,pos,len,?_,sa,sy,sz,dw.trans dw'.symm,fy,fz,fw,
    p,q,r,order,tp,tq,tr,by omega⟩
  have au := P.step_back eu
  have zy := P.step_back ey
  obtain ⟨c2,_,_,bP,uS,pm⟩ := P.start_arms hs surface go eb au (.inl l2) (.inl l3) (.inl l1)
  obtain ⟨c8,_,_,yP,wS,pn⟩ := P.start_arms hs surface go zy ew (.inr l8) (.inr l7) (.inr l9)
  refine ⟨⟨l1,l2,l3,l7,l8,l9⟩,?_,⟨au,eb,zy,ew⟩,⟨c2,c8,pm,pn⟩,
    ⟨bP,yP⟩,⟨uS,wS⟩,P.cut_blocks hs surface go eb ey ew l2 l3 l7 l8 l9⟩
  simp [order]

end Xinghan.Joint
