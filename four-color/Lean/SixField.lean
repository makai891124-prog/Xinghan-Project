import SixMixed
import SixAcross
import SixOrder
import SixTransport

/-!
# 共用内边和跨边的权

从分量外走向分量内读取 passEdge。内边沿初始 B 到 C 读取 innerEdge。
反向一律变号。相邻面之间共用顶点和时刻，两种面规则可拼接。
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

noncomputable def Setup.bridgeField (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (u y : V) : Int :=
  let r := P.history σ
  if P.owner u = some i then
    if P.owner y = some i then
      (if r u 0 = B ∧ r y 0 = C then innerEdge (r u) (r y) else 0) -
      (if r y 0 = B ∧ r u 0 = C then innerEdge (r y) (r u) else 0)
    else -passEdge (r y) (r u)
  else if P.owner y = some i then passEdge (r u) (r y) else 0

theorem Setup.bridge_skew (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (u y : V) :
    P.bridgeField σ i u y = -P.bridgeField σ i y u := by
  by_cases a : P.owner u = some i <;> by_cases b : P.owner y = some i <;>
    simp [Setup.bridgeField,a,b] <;> omega

theorem Setup.bridge_two (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (uy : (cut G v).edge u y) (yz : (cut G v).edge y z)
    (zu : (cut G v).edge z u) (out : P.owner u ≠ some i)
    (my : P.owner y = some i) (mz : P.owner z = some i) :
    P.bridgeField σ i u y + P.bridgeField σ i y z = P.bridgeField σ i u z := by
  obtain ⟨mu,mem⟩ := P.finite.2 _ _ uy
  have nm := (P.finite.2 _ _ zu).1
  have ad : mask c u ≠ (f B).1 := fun eq => out (P.owners_along my ((cut G v).symm uy) eq)
  obtain ⟨cu,au⟩ := P.ad_clock hs ad mu
  have oy := P.open_time hs mem
  have oz := P.open_time hs nm
  have n := P.time_ne hs yz
  have p := P.time_ne hs uy
  have q := P.time_ne hs ((cut G v).symm zu)
  rcases P.seam_ends hs my go mem with ⟨by',ey⟩|⟨cy,ey⟩ <;>
    rcases P.seam_ends hs mz go nm with ⟨bz,ez⟩|⟨cz,ez⟩
  · exact (n 0 (by'.trans bz.symm)).elim
  · have eq := mixed_balance cu au oy oz p q n by' ey cz ez
    simp [Setup.bridgeField,out,my,mz,by',cz]
    omega
  · have eq := mixed_balance cu au oz oy q p (fun t => Ne.symm (n t)) bz ez cy ey
    simp [Setup.bridgeField,out,my,mz,cy,bz]
    omega
  · exact (n 0 (cy.trans cz.symm)).elim

noncomputable def Setup.syncDet (P : Setup G v x l f c) (σ : Bits G v x l c)
    (u z : V) := P.syncX σ u * P.syncH σ z - P.syncX σ z * P.syncH σ u

theorem Setup.bridge_pass (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (ab : P.collar i a b)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (my : P.owner y = some i) (a₀ : stamp (P.history σ a) 0)
    (a₇ : stamp (P.history σ a) 7) :
    passEdge (P.history σ a) (P.history σ y) - passEdge (P.history σ b) (P.history σ y) =
      P.syncDet σ a b := by
  have m := (P.finite.2 _ _ ya).1
  have ba := P.collar_symm ab
  have eq := across_balance (P.collar_clock hs ab) (P.collar_clock hs ba)
    (P.collar_avoid hs ab) (P.collar_avoid hs ba) (P.open_time hs m)
    (P.time_ne hs ab.2.2.1) (P.time_ne hs ((cut G v).symm ya)) (P.time_ne hs by')
    (P.seam_ends hs my go m) a₀ a₇
  rw [eq,Setup.syncDet,P.syncH_zero hs ab a₀ a₇,P.syncX_four hs ab a₀]
  by_cases on : stamp (P.history σ a) 4
  · rw [P.syncH_of_not_four hs ba ((P.collar_pair hs ab).1 4 on)]
    simp [unitOf,on,(P.collar_pair hs ab).1 4 on]
  · simp [unitOf,on]

end Xinghan.Joint
