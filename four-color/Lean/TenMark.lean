import TenResidue

/-!
# 两种带符号的整数代表

同一条内边正向取初始 B→C。取正代表时，只有原内边权 −1
留下 −2。取负代表时，只有原内边权 1 留下 2。
二者给出可以分别按整数计算的两份记录。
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

noncomputable def signedMark (p : Bool) (w : Time → Ink) : Int :=
  if p then innerMark w % 2 else -(innerMark w % 2)

def remainderJ (p : Bool) (j : Int) : Int :=
  if p then (if j = -1 then -1 else 0) else (if j = 1 then 1 else 0)

theorem lift_mark {r s : Time → Ink} (p : Bool) (or' : OpenTime r)
    (b : r 0 = B) (div : 2 ∣ innerEdge r s - (innerMark s - innerMark r)) :
    signedMark p r + innerEdge r s - signedMark p s = 2 * remainderJ p (innerEdge r s) := by
  have gap : stamp r 3 → ¬ stamp r 5 := fun h => (or'.gap 3 (by decide) h).2
  have lo : -1 ≤ innerEdge r s ∧ innerEdge r s ≤ 1 := by
    unfold innerEdge unitOf
    split <;> split <;> omega
  have even : innerEdge r s ≠ 0 → innerMark r % 2 = 0 := by
    intro n
    have both : stamp r 3 ∨ stamp r 5 := by
      apply byContradiction
      intro no
      apply n
      simp [innerEdge,unitOf,(not_or.mp no).1,(not_or.mp no).2]
    rcases both with h|h
    · simp [innerMark,b,unitOf,h,gap h]
    · simp [innerMark,b,unitOf,h,mt gap (not_not.mpr h)]
  cases p <;> simp only [signedMark,remainderJ,ite_true,Bool.false_eq_true,ite_false] <;>
    by_cases n : innerEdge r s = 0
  all_goals first | omega | have := even n; split <;> omega

noncomputable def Setup.debt (P : Setup G v x l f c) (σ : Bits G v x l c) (p : Bool)
    (y z : V) : Int :=
  let r := P.history σ
  (if r y 0 = B ∧ r z 0 = C then remainderJ p (innerEdge (r y) (r z)) else 0) -
  (if r z 0 = B ∧ r y 0 = C then remainderJ p (innerEdge (r z) (r y)) else 0)

noncomputable def Setup.charge (P : Setup G v x l f c) (σ : Bits G v x l c)
    (p : Bool) (u y z : V) :=
  if P.alignedAt σ u then 0 else P.debt σ p y z

noncomputable def Setup.drift (P : Setup G v x l f c) (σ : Bits G v x l c) (a b : V) :=
  if P.alignedAt σ a then 0 else P.flow σ a b

noncomputable def Setup.wholePass (P : Setup G v x l f c) (σ : Bits G v x l c) (p : Bool)
    (u y : V) : Int :=
  if P.alignedAt σ u then passEdge (P.history σ u) (P.history σ y)
  else signedMark p (P.history σ y)

noncomputable def Setup.wholeField (P : Setup G v x l f c) (σ : Bits G v x l c) (p : Bool)
    (i : K G v x l c) (u y : V) : Int :=
  if P.owner u = some i then
    if P.owner y = some i then 5 * P.bridgeField σ i u y else -5 * P.wholePass σ p y u
  else if P.owner y = some i then 5 * P.wholePass σ p u y else 0

theorem Setup.whole_skew (P : Setup G v x l f c) (σ : Bits G v x l c) (p : Bool)
    (i : K G v x l c) (u y : V) :
    P.wholeField σ p i u y = -P.wholeField σ p i y u := by
  have h := P.bridge_skew σ i u y
  by_cases a : P.owner u = some i <;> by_cases b : P.owner y = some i <;>
    simp [Setup.wholeField,a,b] <;> omega

theorem Setup.whole_two (P : Setup G v x l f c) (p : Bool) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (uy : (cut G v).edge u y) (yz : (cut G v).edge y z)
    (zu : (cut G v).edge z u) (out : P.owner u ≠ some i)
    (my : P.owner y = some i) (mz : P.owner z = some i) :
    P.wholeField σ p i u y + P.wholeField σ p i y z - P.wholeField σ p i u z =
      10 * P.charge σ p u y z := by
  simp only [Setup.wholeField,out,my,mz,ite_false,ite_true,Setup.wholePass,Setup.charge]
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
  have rp := P.time_ne hs uy
  have q := P.time_ne hs ((cut G v).symm zu)
  rcases P.seam_ends hs my go mem with ⟨by',ey⟩|⟨cy,ey⟩ <;>
    rcases P.seam_ends hs mz go nm with ⟨bz,ez⟩|⟨cz,ez⟩
  · exact (n 0 (by'.trans bz.symm)).elim
  · have eq := opposite_balance cu au same oy oz rp q n by' ey cz ez
    have := lift_mark p oy by' eq
    simp [Setup.bridgeField,Setup.debt,my,mz,by',cz]
    omega
  · have eq := opposite_balance cu au same oz oy q rp (fun t => Ne.symm (n t)) bz ez cy ey
    have := lift_mark p oz bz eq
    simp [Setup.bridgeField,Setup.debt,my,mz,cy,bz]
    omega
  · exact (n 0 (cy.trans cz.symm)).elim


end Xinghan.Joint
