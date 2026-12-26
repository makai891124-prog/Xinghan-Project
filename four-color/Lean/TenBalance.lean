import TenMark

/-!
# 任意长混合表的整数分解

在对边上数异侧的有向事件。两份整数余项从两种互斥的
内边时序读出，二者带符号的和分别等于同一个净差。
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

theorem Setup.whole_one (P : Setup G v x l f c) (p : Bool) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (ab : P.collar i a b)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (my : P.owner y = some i) (oa : P.owner a ≠ some i) (ob : P.owner b ≠ some i) :
    P.weight σ a b - (P.blendPot σ b - P.blendPot σ a) - 10 * P.drift σ a b +
      P.wholeField σ p i b y - P.wholeField σ p i a y = 0 := by
  have step {u z} (e : P.collar i u z) : P.alignedAt σ u → P.alignedAt σ z :=
    ad_sync_edge (P.collar_pair hs e) (P.collar_avoid hs e) (P.collar_avoid hs (P.collar_symm e))
  simp only [Setup.wholeField,oa,ob,my,ite_false,ite_true,Setup.blendPot,Setup.wholePass,Setup.drift]
  by_cases s : P.alignedAt σ a
  · simp only [s,step ab s,ite_true]
    have := P.blend_same hs go ab ya by' my s
    omega
  · simp only [s,mt (step (P.collar_symm ab)) s,ite_false]
    have := P.flow_edge hs go ab s
    omega


noncomputable def Setup.outerSum (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  lineSum (P.drift σ) (fs.flatMap (P.collarAt i))

noncomputable def Setup.innerSum (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) (p : Bool) :=
  (fs.map (P.faceLoss i (P.charge σ p))).sum

theorem Setup.integer_balance (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (p : Bool) :
    P.net fs σ i = 10 * (P.outerSum fs σ i + P.innerSum fs σ i p) := by
  have balance := P.transfer_loss surface i (P.wholeField σ p i)
    (fun a b => P.weight σ a b - (P.blendPot σ b - P.blendPot σ a) - 10 * P.drift σ a b)
    (P.charge σ p) (P.whole_skew σ p i)
    (by intro a b r s; simp [Setup.wholeField,r,s])
    (fun _ _ _ face ya _ by' my oa ob =>
      P.whole_one p hs go (P.mem_collar surface (P.link_edge surface face my oa ob)) ya by' my oa ob)
    (fun _ _ _ _ => P.whole_two p hs go)
  rw [line_difference,line_difference,line_ten,P.collar_gradient hs surface i (P.blendPot σ)] at balance
  unfold Setup.outerSum Setup.innerSum
  rw [P.collar_sum hs surface]
  change lineSum (P.weight σ) (fs.flatMap (P.collarAt i)) = _
  omega

theorem Setup.two_readings (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) :
    P.innerSum fs σ i true = P.innerSum fs σ i false := by
  have := P.integer_balance hs surface go true
  have := P.integer_balance hs surface go false
  omega

theorem Setup.odd_balance (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (p : Bool) :
    (20 ∣ P.net fs σ i) ↔ (P.outerSum fs σ i % 2 = P.innerSum fs σ i p % 2) := by
  have := P.integer_balance hs surface go p
  omega

end Xinghan.Joint
