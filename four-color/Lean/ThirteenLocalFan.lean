import ThirteenJunction
import ThirteenStrict

/-!
# 同一份内项的两行联合估计

J 个共同同侧位置各付四单位，另 R 个位置各付三单位。
另一笔 4|I| 加入口数的账仍全由这 R 个位置承担。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time Clock Avoid Stamp Edge)
open Xinghan.ReturnOrder (Frozen)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}

theorem Setup.local_budget (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0) :
    60 * (P.innerSum fs σ i true).natAbs + P.rest fs σ τ i ≤
      4 * ((fs.flatMap (P.collarAt i)).length : Int) := by
  let B (a b : V) := P.bridgeField σ i a b + P.bridgeField τ i a b
  let T (a b : V) :=
    if P.owner a = some i then
      if P.owner b = some i then (0 : Int) else -P.fanRead σ τ b a
    else if P.owner b = some i then P.fanRead σ τ a b else 0
  let R (p : Bool) (a b : V) := orient p (3 * B a b + 4 * T a b)
  let Q (p : Bool) (a b : V) :=
    orient p (15 * (P.sameDet σ a b + P.sameDet τ a b) -
      (P.junctionPot σ τ b - P.junctionPot σ τ a)) - (4 - unitOf (¬ P.sharedAD σ τ a))
  have le (p : Bool) : lineSum (Q p) (fs.flatMap (P.collarAt i)) ≤ 0 := by
    apply P.charge_le surface i (R p)
    · intro a b
      have := P.bridge_skew σ i a b
      have := P.bridge_skew τ i a b
      have eq : T a b = -T b a := by
        by_cases h : P.owner a = some i <;> by_cases k : P.owner b = some i <;> simp [T,h,k]
      unfold R B orient
      split <;> omega
    · intro a b oa ob
      simp [R,B,T,orient,Setup.bridgeField,oa,ob]
    · intro y a b face ya _ by' my oa ob
      have e := P.mem_collar surface (P.link_edge surface face my oa ob)
      have t := P.contribution_unit hs ht surface go go' same same' diff nz e my ya by'
      have h := P.pass_parts hs go e my ya by'
      have k := P.pass_parts ht go' e my ya by'
      unfold Setup.contribution at t
      simp only [Q,R,B,T,oa,ob,my,ite_true,ite_false]
      unfold orient
      split <;> omega
    · intro u y z uy yz zu ou my mz
      have h := P.bridge_two hs go uy yz zu ou my mz
      have k := P.bridge_two ht go' uy yz zu ou my mz
      have e := P.fan_stay hs go τ uy yz zu my mz
      simp only [R,B,T,ou,my,mz,ite_true,ite_false]
      unfold orient
      split <;> omega
  have total (p : Bool) (L : List (Ten.Edge V)) :
      lineSum (Q p) L = orient p (15 * (lineSum (P.sameDet σ) L + lineSum (P.sameDet τ) L) -
        lineSum (fun a b => P.junctionPot σ τ b - P.junctionPot σ τ a) L) -
        4 * L.length + lineSum (fun a _ => unitOf (¬ P.sharedAD σ τ a)) L := by
    induction L with
    | nil => simp [lineSum,orient]
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      simp only [line_cons,ih,List.length_cons]
      unfold Q orient
      split <;> omega
  have up := le true
  have down := le false
  rw [total,P.inner_on_collar hs surface go,P.inner_on_collar ht surface go',
    P.collar_gradient hs surface i (P.junctionPot σ τ)] at up down
  simp only [orient,ite_true,ite_false,Bool.false_eq_true] at up down
  unfold Setup.rest
  have := P.inner_rigid hs ht surface go go' same same'
  omega

theorem Setup.inner_two_rows (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    16 * (P.innerSum fs σ i true).natAbs ≤ (fs.flatMap (P.collarAt i)).length := by
  by_cases nz : P.innerSum fs σ i true = 0
  · simp [nz]
  have := P.local_budget hs ht surface go go' same same' diff nz
  have e := P.combined_cost hs ht surface go go' same same' diff nz
  unfold Setup.rest at *
  omega

theorem Setup.strict_length (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0) (gate : P.gateAt fs i a b) (hit : P.port σ a) :
    4 * (P.innerSum fs σ i true).natAbs + 2 ≤ P.rest fs σ τ i ∧
    16 * (P.innerSum fs σ i true).natAbs + 2 ≤ (fs.flatMap (P.collarAt i)).length := by
  have := P.local_budget hs ht surface go go' same same' diff nz
  have := P.port_strict hs ht surface go go' same same' diff nz gate hit
  obtain ⟨k,hk⟩ := P.rest_even hs ht surface i
  obtain ⟨n,hn⟩ := P.collar_even hs surface i
  omega

end Xinghan.Joint
