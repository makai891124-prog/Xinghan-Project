import ThirteenFourPart

/-! 同一处不能给两个净量各出一份。 -/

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

theorem Setup.four_share_bound (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    ((P.shareSum fs σ τ i true).natAbs : Int) + (P.shareSum fs σ τ i false).natAbs +
    (P.shareSum fs τ σ i true).natAbs + (P.shareSum fs τ σ i false).natAbs ≤
      2 * P.rawSize fs σ τ i 4 := by
  let A := P.shareAt σ τ true
  let B := P.shareAt σ τ false
  let C := P.shareAt τ σ true
  let D := P.shareAt τ σ false
  have bound (L : List (Face V)) (sub : L ⊆ fs.flatMap (P.tips i)) :
      ((tipSum A L).natAbs : Int) + (tipSum B L).natAbs + (tipSum C L).natAbs +
        (tipSum D L).natAbs ≤
      2 * (tipSum (P.rawTick σ τ 4 true) L + tipSum (P.rawTick σ τ 4 false) L) := by
    induction L with
    | nil => simp [tipSum]
    | cons item L ih =>
      obtain ⟨y,a,b⟩ := item
      have mem : (y,a,b) ∈ fs.flatMap (P.tips i) := sub List.mem_cons_self
      obtain ⟨_,my,ya,by',ab⟩ := P.tip_spec surface mem
      have v := ih (fun _ k => sub (List.mem_cons_of_mem _ k))
      have h : ((A y a b).natAbs : Int) + (B y a b).natAbs + (C y a b).natAbs + (D y a b).natAbs =
          2 * (P.rawTick σ τ 4 true y a b + P.rawTick σ τ 4 false y a b) :=
        (P.four_part hs ht go go' same same' diff ab my ya by').1
      have add (Q : V → V → V → Int) :
          (tipSum Q ((y,a,b) :: L)).natAbs ≤ (Q y a b).natAbs + (tipSum Q L).natAbs := by
        simp only [tipSum,List.map_cons,List.sum_cons]
        omega
      have r (Q : V → V → V → Int) : tipSum Q ((y,a,b) :: L) = Q y a b + tipSum Q L := by
        simp [tipSum]
      rw [r (P.rawTick σ τ 4 true),r (P.rawTick σ τ 4 false)]
      have := add A
      have := add B
      have := add C
      have := add D
      omega
  exact bound _ (fun _ h => h)

theorem Setup.raw_four_cost (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    (P.outerSum fs σ i).natAbs + (P.outerSum fs τ i).natAbs +
      (P.innerSum fs σ i true + P.outerSum fs σ i).natAbs +
      (P.innerSum fs σ i true + P.outerSum fs τ i).natAbs ≤ P.rawSize fs σ τ i 4 ∧
    10 * (P.outerSum fs σ i).natAbs + 10 * (P.outerSum fs τ i).natAbs +
      (P.net fs σ i).natAbs + (P.net fs τ i).natAbs ≤ 10 * P.rawSize fs σ τ i 4 := by
  have h := P.four_share_bound hs ht surface go go' same same' diff
  have s := P.cross_total hs ht surface go go' same same' diff
  have t := P.cross_total ht hs surface go' go same' same (Ne.symm diff)
  have r := P.inner_rigid hs ht surface go go' same same'
  rw [s.1,s.2.1,t.1,t.2.1,← r] at h
  rw [s.2.2,t.2.2,s.2.1,t.2.1,← r]
  omega

end Xinghan.Joint
