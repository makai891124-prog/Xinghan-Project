import TwelveRegionPin
import TwelveOrderBlock

/-!
# 两个时刻的共同必经点与两组半程必经点

所有证据从同一条非零积分闭路上选取。允许在第 8 层访问多个顶点，
但 7 和 9 两个邻点在这里共用同一个第 8 层顶点。
-/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Shadow.Seat
open Xinghan.Kempe (Walk Link Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b y z u w : V}
  {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

structure Setup.bothBlocks (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) (es : List (V × V))
    (u a b y z w : V) : Prop where
  levels : P.coilLevel σ u = 1 ∧ P.coilLevel σ a = 2 ∧ P.coilLevel σ b = 3 ∧
           P.coilLevel σ y = 7 ∧ P.coilLevel σ z = 8 ∧ P.coilLevel σ w = 9
  contacts : ((a,u) ∈ es ∨ (u,a) ∈ es) ∧ ((a,b) ∈ es ∨ (b,a) ∈ es) ∧
             ((z,y) ∈ es ∨ (y,z) ∈ es) ∧ ((z,w) ∈ es ∨ (w,z) ∈ es)
  step : P.innerStep fs σ i a u ∧ P.innerStep fs σ i a b ∧
         P.innerStep fs σ i z y ∧ P.innerStep fs σ i z w
  first : P.start σ a = f B ∧ P.start σ z = f B ∧ P.mustPass σ a ∧ P.mustPass σ z
  nearP : Link (cut G v).edge (P.start σ) (f A) (f C) (x p) b ∧
          Link (cut G v).edge (P.start σ) (f A) (f C) (x p) y
  nearS : Link (cut G v).edge (P.start σ) (f A) (f C) (x s) u ∧
          Link (cut G v).edge (P.start σ) (f A) (f C) (x s) w
  fifth : P.cutBlocks σ a b y z w

theorem Setup.both_blocks (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    {es : List (V × V)} (loop : Travel (P.innerStep fs σ i) a a es)
    (nz : lineSum (P.debt σ true) es ≠ 0) :
    ∃ u a b y z w, P.bothBlocks fs σ i es u a b y z w := by
  obtain ⟨d,d2,⟨u,du,ed,hu⟩,b,db,eb,hb⟩ :=
    P.through_level hs surface go loop nz 2 (by decide) (by decide)
  obtain ⟨z,z8,⟨y,zy,ey,hy⟩,w,zw,ew,hw⟩ :=
    P.through_level hs surface go loop nz 8 (by decide) (by decide)
  obtain ⟨c2,_,_,bP,uS,pm⟩ := P.start_arms hs surface go eb ed (.inl d2) (.inl hb) (.inl hu)
  obtain ⟨c8,_,_,yP,wS,pn⟩ := P.start_arms hs surface go ey ew (.inr z8) (.inr hy) (.inr hw)
  exact ⟨u,d,b,y,z,w,⟨hu,d2,hb,hy,z8,hw⟩,⟨du,db,zy,zw⟩,⟨ed,eb,ey,ew⟩,⟨c2,c8,pm,pn⟩,
    ⟨bP,yP⟩,⟨uS,wS⟩,P.cut_blocks hs surface go eb (P.step_back ey) ew d2 hb hy z8 hw⟩

end Xinghan.Joint
