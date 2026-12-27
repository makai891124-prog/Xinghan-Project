import ThirteenCrossFace

/-!
# 同一批绝对值四的余位分别记录外项与净量

在 σ 的入口上读 τ 的双高部分，总量是 2Oσ。
在 σ 入口之外读 τ，其余总量是 −Nσ/5。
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

noncomputable def Setup.shareSum (P : Setup G v x l f c)
    (fs : List (Face V)) (σ τ : Bits G v x l c) (i : K G v x l c) (inside : Bool) :=
  tipSum (P.shareAt σ τ inside) (fs.flatMap (P.tips i))

theorem Setup.cross_total (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    P.shareSum fs σ τ i true = 2 * P.outerSum fs σ i ∧
    P.shareSum fs σ τ i false = -2 * (P.innerSum fs σ i true + P.outerSum fs σ i) ∧
    P.net fs σ i = -5 * P.shareSum fs σ τ i false := by
  let T := P.plusMark σ τ
  have vanish := P.tip_telescopes surface i T (by
    intro u y z uy yz zu off my mz
    unfold T Setup.plusMark
    rw [P.mark_stay hs go τ uy yz zu off my mz])
  have total (L : List (Face V)) (sub : L ⊆ fs.flatMap (P.tips i)) :
      tipSum (P.shareAt σ τ true) L =
        2 * tipSum (fun _ => P.drift σ) L + tipSum (fun y a b => T b y - T a y) L ∧
      tipSum (P.shareAt σ τ true) L + tipSum (P.shareAt σ τ false) L =
        tipSum (P.highPart τ) L := by
    induction L with
    | nil => simp [tipSum]
    | cons item L ih =>
      obtain ⟨y,a,b⟩ := item
      have mem : (y,a,b) ∈ fs.flatMap (P.tips i) := sub List.mem_cons_self
      obtain ⟨_,my,ya,by',ab⟩ := P.tip_spec surface mem
      have t := ih (fun _ k => sub (List.mem_cons_of_mem _ k))
      have z : P.shareAt σ τ true y a b =
          2 * P.drift σ a b + (T b y - T a y) :=
        P.cross_face hs ht go go' same same' diff ab my ya by'
      have add := P.share_add σ τ y a b
      simp only [tipSum,List.map_cons,List.sum_cons] at t ⊢
      omega
  have k := total _ (fun _ m => m)
  rw [vanish,P.tip_forget_sum i fs (P.drift σ),P.high_total ht surface go',
    ← P.inner_rigid hs ht surface go go' same same'] at k
  have n := P.integer_balance hs surface go true
  unfold Setup.shareSum Setup.outerSum
  unfold Setup.outerSum at n
  omega

end Xinghan.Joint
