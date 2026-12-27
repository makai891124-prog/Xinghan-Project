import ThirteenTipBalance

/-!
# 每个实际出现位置的带符号读数

raw 为原始两行之和的两倍，corrected 再减去势差和扇区修正。
两张表的和严格相等，均为 -8I。全程无需假定 I 非零。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface Integrates)
open Xinghan.Ten (stamp Time Edge)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}


open Xinghan.Ten (Face)

noncomputable def Setup.slotRead (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (corrected : Bool) (y a b : V) : Int :=
  2 * (P.oppPass σ a b y + P.oppPass τ a b y) -
    if corrected then
      2 * (P.sharedPot σ τ a - P.sharedPot σ τ b) +
        (P.mark σ τ b y - P.mark σ τ a y)
    else 0

theorem Setup.slot_common (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (c' : Bool) (ab : P.collar i a b) (on' : P.sharedAD σ τ a) (y : V) :
    P.slotRead σ τ c' y a b = 0 := by
  have nb := (P.shared_iff hs ht ab).mp on'
  have a' : ¬ P.port σ a := fun h => h.1 (on'.1.mpr h.2.2)
  have b' : ¬ P.port σ b := fun h => h.1 (nb.1.mpr h.2.2)
  simp [Setup.slotRead,Setup.oppPass,on'.1,on'.2,Setup.sharedPot,on',nb,Setup.mark,a',b']

theorem Setup.slot_total (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (c' : Bool) :
    tipSum (P.slotRead σ τ c') (fs.flatMap (P.tips i)) = -8 * P.innerSum fs σ i true := by
  let M (a b : V) := if c' ∧ P.owner a ≠ some i ∧ P.owner b = some i
    then P.mark σ τ a b else 0
  let R (a b : V) := 2 * (P.bridgeField σ i a b + P.bridgeField τ i a b) + M a b - M b a
  let pot (a : V) := if c' then P.sharedPot σ τ a else 0
  have cancel : tipSum (fun y a b => R b y - R a y) (fs.flatMap (P.tips i)) = 0 := by
    apply P.tip_balance surface i R
    · intro a b
      have := P.bridge_skew σ i a b
      have := P.bridge_skew τ i a b
      unfold R
      omega
    · intro a b oa ob
      simp [R,M,Setup.bridgeField,oa,ob]
    · intro u y z uy yz zu off my mz
      have h := P.bridge_two hs go uy yz zu off my mz
      have k := P.bridge_two ht go' uy yz zu off my mz
      have t := P.mark_stay hs go τ uy yz zu off my mz
      cases c' <;> simp [R,M,off,my,mz] <;> omega
  have sum (L : List (Face V)) (sub : L ⊆ fs.flatMap (P.tips i)) :
      tipSum (P.slotRead σ τ c') L + tipSum (fun y a b => R b y - R a y) L =
      -2 * (tipSum (fun _ a b => P.sameDet σ a b) L +
        tipSum (fun _ a b => P.sameDet τ a b) L -
        tipSum (fun _ a b => pot b - pot a) L) := by
    induction L with
    | nil => simp [tipSum]
    | cons e L ih =>
      obtain ⟨y,a,b⟩ := e
      have m := sub List.mem_cons_self
      obtain ⟨_,my,ya,by',ab⟩ := P.tip_spec surface m
      have oa : P.owner a ≠ some i := fun h => ab.1 (P.owner_tag h).1
      have ob : P.owner b ≠ some i := fun h => ab.2.1 (P.owner_tag h).1
      have h := P.pass_parts hs go ab my ya by'
      have k := P.pass_parts ht go' ab my ya by'
      have t := ih (fun _ g => sub (List.mem_cons_of_mem _ g))
      have eq : P.slotRead σ τ c' y a b + (R b y - R a y) =
          -2 * (P.sameDet σ a b + P.sameDet τ a b - (pot b - pot a)) := by
        cases c' <;> simp [Setup.slotRead,R,M,pot,oa,ob,my] <;> omega
      simp only [tipSum,List.map_cons,List.sum_cons] at t ⊢
      omega
  have k := sum _ (fun _ h => h)
  rw [cancel,P.tip_forget_sum i fs (P.sameDet σ),P.tip_forget_sum i fs (P.sameDet τ),
    P.tip_forget_sum i fs (fun a b => pot b - pot a),P.collar_gradient hs surface i pot,
    P.inner_on_collar hs surface go,P.inner_on_collar ht surface go'] at k
  have := P.inner_rigid hs ht surface go go' same same'
  omega

end Xinghan.Joint
