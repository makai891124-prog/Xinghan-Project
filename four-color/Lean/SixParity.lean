import SixMod

/-!
# 两类对边共用同一条内边

内边永远读五倍的原有内边权。同侧跨边沿用原传递量，异侧跨边
改读内点标记。在一张面上直接得到模十的关系，再按重数相加。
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

def Setup.alignedAt (P : Setup G v x l f c) (σ : Bits G v x l c) (u : V) :=
  stamp (P.history σ u) 0 ↔ stamp (P.history σ u) 7

noncomputable def Setup.blendPot (P : Setup G v x l f c) (σ : Bits G v x l c) (u : V) : Int :=
  if P.alignedAt σ u then P.syncPot σ u else P.axisPot σ u

noncomputable def Setup.blendPass (P : Setup G v x l f c) (σ : Bits G v x l c)
    (u y : V) : Int :=
  if P.alignedAt σ u then passEdge (P.history σ u) (P.history σ y)
  else innerMark (P.history σ y)

noncomputable def Setup.blendField (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (u y : V) : Int :=
  if P.owner u = some i then
    if P.owner y = some i then 5 * P.bridgeField σ i u y else -5 * P.blendPass σ y u
  else if P.owner y = some i then 5 * P.blendPass σ u y else 0

theorem Setup.blend_skew (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (u y : V) :
    P.blendField σ i u y = -P.blendField σ i y u := by
  have h := P.bridge_skew σ i u y
  by_cases a : P.owner u = some i <;> by_cases b : P.owner y = some i <;>
    simp [Setup.blendField,a,b] <;> omega

theorem Setup.blend_two (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (uy : (cut G v).edge u y) (yz : (cut G v).edge y z)
    (zu : (cut G v).edge z u) (out : P.owner u ≠ some i)
    (my : P.owner y = some i) (mz : P.owner z = some i) :
    10 ∣ P.blendField σ i u y + P.blendField σ i y z - P.blendField σ i u z := by
  simp only [Setup.blendField,out,my,mz,ite_false,ite_true,Setup.blendPass]
  by_cases same : P.alignedAt σ u
  · have h := P.bridge_two hs go uy yz zu out my mz
    simp only [Setup.bridgeField,out,my,mz,ite_false,ite_true] at h
    simp only [Setup.bridgeField,my,mz,same,ite_true]
    omega
  simp only [same,ite_false]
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
  · have eq := opposite_balance cu au same oy oz p q n by' ey cz ez
    simp [Setup.bridgeField,my,mz,by',cz]
    omega
  · have eq := opposite_balance cu au same oz oy q p (fun t => Ne.symm (n t)) bz ez cy ey
    simp [Setup.bridgeField,my,mz,cy,bz]
    omega
  · exact (n 0 (cy.trans cz.symm)).elim


theorem Setup.blend_same (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (ab : P.collar i a b)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (my : P.owner y = some i) (s : P.alignedAt σ a) :
    P.weight σ a b - (P.syncPot σ b - P.syncPot σ a) =
      5 * (passEdge (P.history σ a) (P.history σ y) -
        passEdge (P.history σ b) (P.history σ y)) := by
  rcases P.coincide hs ab s with p|p
  · rw [P.sync_weight hs ab p.1 p.2,P.bridge_pass hs go ab ya by' my p.1 p.2]
    unfold Setup.syncDet
    omega
  · have ba := P.collar_symm ab
    have h := P.bridge_pass hs go ba ((cut G v).symm by') ((cut G v).symm ya) my p.1 p.2
    rw [P.weight_skew σ a b,P.sync_weight hs ba p.1 p.2]
    unfold Setup.syncDet at h
    omega

theorem Setup.blend_one (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (ab : P.collar i a b)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (my : P.owner y = some i) (oa : P.owner a ≠ some i) (ob : P.owner b ≠ some i) :
    10 ∣ P.weight σ a b - (P.blendPot σ b - P.blendPot σ a) +
      P.blendField σ i b y - P.blendField σ i a y := by
  have step {u z} (e : P.collar i u z) : P.alignedAt σ u → P.alignedAt σ z :=
    ad_sync_edge (P.collar_pair hs e) (P.collar_avoid hs e) (P.collar_avoid hs (P.collar_symm e))
  simp only [Setup.blendField,oa,ob,my,ite_false,ite_true,Setup.blendPot,Setup.blendPass]
  by_cases s : P.alignedAt σ a
  · simp only [s,step ab s,ite_true]
    have := P.blend_same hs go ab ya by' my s
    omega
  · simp only [s,mt (step (P.collar_symm ab)) s,ite_false]
    have := P.flow_edge hs go ab s
    omega

theorem Setup.net_ten (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (i : K G v x l c) : 10 ∣ P.net fs σ i := by
  by_cases eq : P.out σ i = σ i
  · rw [P.net_zero fs eq]; exact Int.dvd_zero _
  have div := P.transfer_mod 10 surface i (P.blendField σ i)
    (fun a b => P.weight σ a b - (P.blendPot σ b - P.blendPot σ a))
    (P.blend_skew σ i) (by intro a b r s; simp [Setup.blendField,r,s])
    (fun _ _ _ face ya _ by' my oa ob =>
      P.blend_one hs eq (P.mem_collar surface (P.link_edge surface face my oa ob)) ya by' my oa ob)
    (fun _ _ _ => P.blend_two hs eq)
  rw [line_difference,P.collar_gradient hs surface i (P.blendPot σ),Int.sub_zero] at div
  rw [P.collar_sum hs surface]
  exact div

end Xinghan.Joint
