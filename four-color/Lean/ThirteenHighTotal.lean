import ThirteenHighPart

/-! 把所有相邻扇区共用的跨边读数取差求和。 -/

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

theorem Setup.tip_telescopes (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (i : K G v x l c) (T : V → V → Int)
    (stay : ∀ u y z, (cut G v).edge u y → (cut G v).edge y z → (cut G v).edge z u →
      P.owner u ≠ some i → P.owner y = some i → P.owner z = some i → T u y = T u z) :
    tipSum (fun y a b => T b y - T a y) (fs.flatMap (P.tips i)) = 0 := by
  let U (u y) := if P.owner u ≠ some i ∧ P.owner y = some i then T u y else 0
  let R (u y) := U u y - U y u
  have close : tipSum (fun y a b => R b y - R a y) (fs.flatMap (P.tips i)) = 0 := by
    apply P.tip_balance surface i R
    · intro a b
      unfold R
      omega
    · intro a b oa ob
      simp [R,U,oa,ob]
    · intro u y z uy yz zu out my mz
      simp [R,U,out,my,mz,stay u y z uy yz zu out my mz]
  rw [← close]
  unfold tipSum
  congr 1
  apply List.map_congr_left
  rintro ⟨y,a,b⟩ h
  obtain ⟨_,my,_,_,ab⟩ := P.tip_spec surface h
  have oa : P.owner a ≠ some i := fun t => ab.1 (P.owner_tag t).1
  have ob : P.owner b ≠ some i := fun t => ab.2.1 (P.owner_tag t).1
  simp [R,U,my,oa,ob]

theorem Setup.high_total (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) :
    tipSum (P.highPart σ) (fs.flatMap (P.tips i)) = -2 * P.innerSum fs σ i true := by
  let B := P.bridgeField σ i
  let W := P.lowField σ
  have base : tipSum (fun y a b => B b y - B a y) (fs.flatMap (P.tips i)) = 0 := by
    apply P.tip_balance surface i B (P.bridge_skew σ i)
    · intro a b oa ob
      simp [B,Setup.bridgeField,oa,ob]
    · intro u y z uy yz zu out my mz
      unfold B
      rw [P.bridge_two hs go uy yz zu out my mz,Int.sub_self]
  have low := P.tip_telescopes surface i W (fun _ _ _ => P.low_stay hs go)
  have field (L : List (Face V)) (sub : L ⊆ fs.flatMap (P.tips i)) :
      tipSum (P.highPart σ) L + tipSum (fun _ => P.sameDet σ) L +
      tipSum (fun y a b => B b y - B a y) L = tipSum (fun y a b => W b y - W a y) L := by
    induction L with
    | nil => simp [tipSum]
    | cons e L ih =>
      obtain ⟨y,a,b⟩ := e
      have mem : (y,a,b) ∈ fs.flatMap (P.tips i) := sub List.mem_cons_self
      obtain ⟨_,my,ya,by',ab⟩ := P.tip_spec surface mem
      have t := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have z : B a y - B b y = P.sameDet σ a b + P.oppPass σ a b y :=
        P.pass_parts hs go ab my ya by'
      have k : P.oppPass σ a b y = P.highPart σ y a b + W a y - W b y :=
        P.share_face hs go ab my ya by'
      simp only [tipSum,List.map_cons,List.sum_cons] at t ⊢
      omega
  have h := field _ (fun _ t => t)
  rw [base,low,P.tip_forget_sum i fs (P.sameDet σ),P.inner_on_collar hs surface go] at h
  omega

end Xinghan.Joint
