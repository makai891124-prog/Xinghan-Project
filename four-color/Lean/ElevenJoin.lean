import ElevenMiddle
import ElevenRoadLate
import ElevenTightFace

/-! 五个顶点先于阻挡路量化。它们来自同一条线积分非零的交界圈。 -/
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

def criticalLevel (k : Int) := k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 8 ∨ k = 9

def Setup.fiveCuts (P : Setup G v x l f c) (σ : Bits G v x l c) (i : K G v x l c) :=
  ∀ k, criticalLevel k → ∃ y, P.owner y = some i ∧ P.coilLevel σ y = k ∧ P.halfCut σ y

theorem Setup.loop_cuts (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    {es : List (V × V)} (loop : Travel (P.innerStep fs σ i) a a es)
    (nz : lineSum (P.debt σ true) es ≠ 0) :
    ∀ k, criticalLevel k → ∃ y, P.owner y = some i ∧ P.coilLevel σ y = k ∧
      P.halfCut σ y ∧ ∃ z, ((y,z) ∈ es ∨ (z,y) ∈ es) ∧ P.halfCut σ z := by
  obtain ⟨r,s,m,e,h,g⟩ := P.level_cross hs surface go loop nz 2 (by decide) (by decide)
  obtain ⟨u,w,m',e',h',g'⟩ := P.level_cross hs surface go loop nz 7 (by decide) (by decide)
  obtain ⟨b,d,m'',e'',h'',g''⟩ := P.level_cross hs surface go loop nz 8 (by decide) (by decide)
  obtain ⟨r₂,s₃,_⟩ := P.forced_middle hs surface go e (.inl ⟨h,g⟩)
  obtain ⟨w₈,u₇,_⟩ := P.forced_middle hs surface go (P.step_back e') (.inr ⟨g',.inl h'⟩)
  obtain ⟨b₈,d₉,_⟩ := P.forced_middle hs surface go e'' (.inr ⟨h'',.inr g''⟩)
  rintro k (rfl|rfl|rfl|rfl|rfl)
  · exact ⟨r,e.1,h,r₂,s,m,s₃⟩
  · exact ⟨s,e.2.1,g,s₃,r,m.symm,r₂⟩
  · exact ⟨u,e'.1,h',u₇,w,m',w₈⟩
  · exact ⟨w,e'.2.1,g',w₈,u,m'.symm,u₇⟩
  · exact ⟨d,e''.2.1,g'',d₉,b,m''.symm,b₈⟩

theorem Setup.inner_five (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (nz : P.innerSum fs σ i true ≠ 0) : P.fiveCuts σ i := by
  obtain ⟨a,es,t,_,pos,_⟩ := P.nonzero_coil hs surface go nz
  intro k hk
  obtain ⟨y,m,h,c,_⟩ := P.loop_cuts hs surface go t (by omega) k hk
  exact ⟨y,m,h,c⟩

theorem Setup.middle_route_zero (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    {k : Int} (key : criticalLevel k)
    (road : P.halfThrough σ (fun y => P.owner y = some i → P.coilLevel σ y ≠ k)) :
    P.innerSum fs σ i true = 0 := by
  apply byContradiction
  intro nz
  obtain ⟨y,m,h,cut⟩ := P.inner_five hs surface go nz k key
  exact cut _ road m h

end Xinghan.Joint
