import TwelveOuterAnchor

/-!
# 两份相反方向记录的联合标高

同时对两个分量取有向差。每条对边分到的两份绝对跳量与入口成本之和不超过一。
-/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time Clock Avoid Face Edge)
open Xinghan.ReturnOrder (Frozen)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e u z w y : V}
  {P : Setup G v x l f c} {σ τ ρ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)}


def smallPair (x y k : Int) :=
  x + y + k ≤ 1 ∧ x - y + k ≤ 1 ∧ -x + y + k ≤ 1 ∧ -x - y + k ≤ 1

noncomputable def foot1 (B₁ B₃ T₁ T₃ X Y bc hit : Prop) : Int :=
  if bc then
    if B₃ then (if T₃ ∨ hit then 4 else if T₁ ∧ ¬ Y then 5 else 3)
    else if hit ∨ (B₁ ∧ ¬ X ∧ (T₃ ∨ T₁ ∧ Y)) then 2 else 1
  else if B₁ ∧ T₁ ∧ X ∧ ¬ Y then 3 else 2

noncomputable def foot2 (B₁ B₃ T₁ T₃ X Y bc : Prop) : Int :=
  if bc then
    if T₃ then (if B₁ ∧ ¬ X then 3 else 2)
    else if ¬ B₃ ∧ B₁ ∧ ¬ X ∧ T₁ ∧ Y then -1 else 0
  else if B₁ ∧ T₁ ∧ ¬ X ∧ Y then 1 else 0

theorem pair_low {B₁ B₃ T₁ T₃ X Y hit : Prop}
    (no : ¬ hit) (opp : Y ↔ ¬ X)
    (left : B₁ ↔ ¬ B₃) (right : T₁ ↔ ¬ T₃)
    (sx : ¬ X → B₁) (ty : ¬ Y → T₁) :
    smallPair (6 * (-unitOf B₃) + foot1 B₁ B₃ T₁ T₃ X Y True hit - (if X then 0 else 2))
      (6 * (-unitOf T₃) + foot2 B₁ B₃ T₁ T₃ X Y True - (if X then 0 else -2))
      (unitOf hit) := by
  unfold smallPair foot1 foot2 unitOf
  grind only

theorem pair_both {B₁ B₃ T₁ T₃ X Y hit : Prop}
    (no : B₁ → ¬ hit) (left : B₁ → ¬ B₃) :
    smallPair (foot1 B₁ B₃ T₁ T₃ X Y True hit - (if B₃ then 4 else 2))
      (foot2 B₁ B₃ T₁ T₃ X Y True - (if T₃ then 2 else 0))
      (unitOf hit) := by
  unfold smallPair foot1 foot2 unitOf
  by_cases a : B₃ <;> by_cases b : T₃ <;> grind only

theorem pair_high {B₁ B₃ T₁ T₃ X Y hit D₄ Z₄ : Prop}
    (no : B₁ → ¬ hit) (left : D₄ → B₁ ∧ X ∧ T₁ ∧ ¬ Y)
    (right : Z₄ → T₁ ∧ Y ∧ B₁ ∧ ¬ X) :
    smallPair (foot1 B₁ B₃ T₁ T₃ X Y False hit - (if D₄ then 4 else 2))
      (foot2 B₁ B₃ T₁ T₃ X Y False - (if Z₄ then 2 else 0))
      (unitOf hit) := by
  unfold smallPair foot1 foot2 unitOf
  grind only

/-- 入口标记可以抽出。只比较两行时取恒假，研究单翻留存时取 dualHit。 -/
noncomputable def Setup.firstLevel (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (flag : V → Prop) (u y : V) : Int :=
  if P.alignedAt σ u ∨ P.alignedAt τ u then 0
  else if stamp (P.history σ u) 0 then
    if P.pole σ u then (if P.faith σ y then 0 else 2)
    else if stamp (P.history σ u) 4 then 4 else 2
  else foot1 (stamp (P.history σ u) 1) (stamp (P.history σ u) 3)
    (stamp (P.history τ u) 1) (stamp (P.history τ u) 3)
    (P.faith σ y) (P.faith τ y) (mask (P.half σ) u = (f B).1) (flag u)

noncomputable def Setup.scale1 (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (i : K G v x l c) (u y : V) : Int := P.firstLevel σ τ (P.dualHit σ i) u y

noncomputable def Setup.scale2 (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (u y : V) : Int :=
  if P.alignedAt σ u ∨ P.alignedAt τ u then 0
  else if stamp (P.history σ u) 0 then
    if P.pole σ u then (if P.faith σ y then 0 else -2)
    else if stamp (P.history τ u) 4 then 2 else 0
  else foot2 (stamp (P.history σ u) 1) (stamp (P.history σ u) 3)
    (stamp (P.history τ u) 1) (stamp (P.history τ u) 3)
    (P.faith σ y) (P.faith τ y) (mask (P.half σ) u = (f B).1)

theorem Setup.levels_transfer (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (flag : V → Prop)
    (ou : P.owner u ≠ some i) (my : P.owner y = some i) (mz : P.owner z = some i)
    (uy : (cut G v).edge u y) (uz : (cut G v).edge u z) (zy : (cut G v).edge z y) :
    P.firstLevel σ τ flag u y = P.firstLevel σ τ flag u z ∧
    P.scale2 σ τ u y = P.scale2 σ τ u z := by
  have ad : mask c u ≠ (f B).1 := fun h => ou (P.owners_along my ((cut G v).symm uy) h)
  have a := fun h => P.pole_transfer hs go ad h my mz uy uz zy
  have s := fun h => P.one_transfer hs h my mz uy uz zy
  have t := fun h => P.one_transfer ht h my mz uy uz zy
  unfold Setup.firstLevel Setup.scale2 foot1 foot2
  grind only

theorem Setup.scales_transfer (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i)
    (ou : P.owner u ≠ some i) (my : P.owner y = some i) (mz : P.owner z = some i)
    (uy : (cut G v).edge u y) (uz : (cut G v).edge u z) (zy : (cut G v).edge z y) :
    P.scale1 σ τ i u y = P.scale1 σ τ i u z ∧
    P.scale2 σ τ u y = P.scale2 σ τ u z :=
  P.levels_transfer hs ht go (P.dualHit σ i) ou my mz uy uz zy

theorem Setup.low_bit (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (db : P.collar i d b) (pole : P.pole σ d) :
    (stamp (P.history σ b) 1 ↔ ¬ stamp (P.history σ b) 3) ∧
    P.drift σ d b = -unitOf (stamp (P.history σ b) 3) := by
  have bd := P.collar_symm db
  have db' := P.collar_pair hs db
  have b7 := (Ten.seven_edge db' (P.collar_avoid hs db)
    (P.collar_avoid hs bd)).resolve_left pole.2.1
  have m := P.across_step hs go db pole.1 b7
  have d3 := (not_or.mp (mt (P.mid_bit hs db).mp pole.2.2)).1
  have off : ¬ P.alignedAt σ d := fun h => pole.2.1 (h.mp pole.1)
  have rev : ¬ P.moveEvent σ b d := fun h => m.off0 h.1
  refine ⟨⟨fun k => (m.right 1 k).2,Ten.first_window m.left db' pole.1 d3 (mt m.gate.1 d3)⟩,?_⟩
  simp [Setup.drift,off,Setup.flow,rev,(P.pole_neighbor hs go db pole).2,unitOf]

theorem Setup.high_bit (P : Setup G v x l f c) (hs : P.live σ)
    (db : P.collar i d b) (d0 : stamp (P.history σ d) 0)
    (bc : mask (P.half σ) d = (f B).1) :
    P.drift σ d b = 0 ∧ (mask (P.half σ) b = (f B).1 →
      (stamp (P.history σ d) 4 ↔ stamp (P.history σ b) 3)) := by
  have bd := P.collar_symm db
  have db' := P.collar_pair hs db
  have rev : ¬ P.moveEvent σ b d := fun h => db'.1 0 d0 h.1
  have no : ¬ P.moveEvent σ d b := fun h =>
    ((P.center_iff hs db).mp (P.event_center hs bd h)).2 bc
  refine ⟨by simp [Setup.drift,Setup.flow,rev,no,unitOf],fun e => ?_⟩
  exact ⟨fun h => ((P.mid_bit hs bd).mpr e).resolve_right (db'.1 4 h),
    fun h => ((P.mid_bit hs db).mpr bc).resolve_left ((P.collar_pair hs bd).1 3 h)⟩

end Xinghan.Joint
