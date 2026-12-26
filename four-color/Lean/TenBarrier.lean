import TenCoil
import TenCrossX
import TenOctXHits
import TenGateXCut

/-!
# 两侧根路径和所有 BD 阻挡路的共同截集

不要求表中所有对边同型。一个非零外项提供同一处入口，
它产生的两份 AC 命中条件同时限制任取的两条 BD 路。
-/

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

open Xinghan.Kempe (Link)

theorem Setup.outer_event (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (nz : P.outerSum fs σ i ≠ 0) :
    ∃ b d, P.gateAt fs i b d ∧ P.collar i b d ∧ P.moveEvent σ d b := by
  apply byContradiction
  intro no
  apply nz
  apply SignCube.sum_zero
  rintro ⟨b,d⟩ m
  have edge := P.mem_collar surface m
  have p : ¬ P.moveEvent σ d b := fun h => no ⟨b,d,.inl m,edge,h⟩
  have q : ¬ P.moveEvent σ b d := fun h => no ⟨d,b,.inr m,P.collar_symm edge,h⟩
  change P.drift σ b d = 0
  simp [Setup.drift,Setup.flow,unitOf,p,q]

def Setup.dividesRoads (P : Setup G v x l f c) (σ : Bits G v x l c) (i : K G v x l c) :=
  ∀ R S : V → Prop, P.bdThrough σ R → P.bdThrough (toggleAt i σ) S →
    ∃ y z, y ≠ z ∧ i.val y ∧ i.val z ∧ S y ∧ R z ∧
      P.start σ y = f C ∧ P.start σ z = f B ∧
      runHit G v x f (P.start σ) 0 y ∧ ¬ runHit G v x f (P.start (toggleAt i σ)) 0 z

theorem Setup.road_pair (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (nz : P.outerSum fs σ i ≠ 0) :
    P.dividesRoads σ i ∧
    ∃ b d, P.gateAt fs i b d ∧ P.moveEvent σ d b ∧ P.lostGate σ i b ∧
      Link (cut G v).edge (P.start σ) (f A) (f C) (x Seat.p) b ∧
      Link (cut G v).edge (P.start (toggleAt i σ)) (f A) (f C) (x Seat.s) b := by
  obtain ⟨b,d,gate,edge,evt⟩ := P.outer_event surface nz
  exact ⟨fun _ _ old new => P.event_bd hs ht edge evt old new,b,d,gate,evt,
    P.lost_opening hs ht edge evt.2.2.2 evt.2.1 evt.1,P.event_roots hs ht edge evt⟩

/-- 允许路穿过分量，只要求在所穿过的顶点上避开特定命中类型。 -/
def Setup.roadEscape (P : Setup G v x l f c) (σ : Bits G v x l c) (i : K G v x l c) :=
  P.bdThrough σ (fun z => i.val z → runHit G v x f (P.start (toggleAt i σ)) 0 z) ∨
  P.bdThrough (toggleAt i σ) (fun y => i.val y → ¬ runHit G v x f (P.start σ) 0 y)

theorem Setup.miss_cut (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live (toggleAt i σ))
    (safe : P.roadEscape σ i) : ¬ P.dividesRoads σ i := by
  intro all
  have plain {ρ} (h : P.live ρ) : P.bdThrough ρ (fun _ => True) :=
    Fixed.stay_inside (P.bd_walk h) (fun _ m => ⟨trivial,m.ends⟩)
  rcases safe with r|r
  · obtain ⟨_,_,_,_,mz,_,rz,_,_,_,lost⟩ := all _ _ r (plain ht)
    exact lost (rz mz)
  · obtain ⟨_,_,_,my,_,sy,_,_,_,hit,_⟩ := all _ _ (plain hs) r
    exact sy my hit

theorem Setup.only_inner (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live (toggleAt i σ))
    (surface : Surface (cut G v).edge x fs) (safe : P.roadEscape σ i) :
    P.outerSum fs σ i = 0 := by
  exact byContradiction fun nz => P.miss_cut hs ht safe (P.road_pair hs ht surface nz).1

theorem Setup.outer_bypass (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (go : P.out σ i ≠ σ i)
    (nz : P.outerSum fs σ i ≠ 0) :
    ∃ b d z t, P.gateAt fs i b d ∧ P.moveEvent σ d b ∧ P.lostGate σ i b ∧
      P.gateAt fs i z t ∧ z ≠ b ∧ P.sharedPrefix σ i z ∧
      ∀ r, P.collar i z r → stamp (P.history σ z) 7 → P.portalRule σ z r := by
  obtain ⟨b,d,gate,edge,e⟩ := P.outer_event surface nz
  obtain ⟨z,t,g,n,p,r⟩ := P.across_bypass hs ht surface links go edge e.2.2.2 e.2.1 e.1
  exact ⟨b,d,z,t,gate,e,P.lost_opening hs ht edge e.2.2.2 e.2.1 e.1,g,n,p,r⟩

end Xinghan.Joint
