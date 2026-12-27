import TwelveOuter

/-! 在同一个内点读取两种相反的本位方向。 -/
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


def Setup.slot (P : Setup G v x l f c) (σ : Bits G v x l c) (b y : V) :=
  stamp (P.history σ b) 1 ∧ stamp (P.history σ b) 4 ∧ ¬ P.faith σ y

noncomputable def Setup.firstGauge (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (u y : V) : Int :=
  if P.alignedAt σ u then 0
  else if P.slot σ u y ∨ P.pole σ u ∧ ¬ P.faith σ y then 2
  else P.heightSix σ i u

noncomputable def Setup.secondGauge (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (u y : V) : Int :=
  if P.slot σ u y then (if stamp (P.history τ u) 3 then 1 else -1)
  else if P.pole τ u ∧ P.faith τ y then -2 else 0

theorem Setup.gauges_transfer (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (ou : P.owner u ≠ some i) (my : P.owner y = some i) (mz : P.owner z = some i)
    (uy : (cut G v).edge u y) (uz : (cut G v).edge u z) (zy : (cut G v).edge z y) :
    P.firstGauge σ i u y = P.firstGauge σ i u z ∧
    P.secondGauge σ τ u y = P.secondGauge σ τ u z := by
  have ad : mask c u ≠ (f B).1 := fun h => ou (P.owners_along my ((cut G v).symm uy) h)
  have a := fun h => P.pole_transfer hs go ad h my mz uy uz zy
  have b := fun h => P.pole_transfer ht go' ad h my mz uy uz zy
  have s := fun h => P.one_transfer hs h my mz uy uz zy
  unfold Setup.firstGauge Setup.secondGauge Setup.slot
  grind only

theorem Setup.mark_opposite (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (diff : σ i ≠ τ i) (ad : mask c d ≠ (f B).1) (dy : (cut G v).edge d y)
    (my : P.owner y = some i) (sd : stamp (P.history σ d) 0) (pole : P.pole τ d) :
    P.faith τ y ↔ ¬ P.faith σ y := by
  have off : mask (P.half σ) d ≠ (f B).1 := by rw [P.half_mask hs ht]; exact pole.2.2
  unfold Setup.faith
  rw [← P.pole_mark hs ad sd off dy,← P.pole_mark ht ad pole.1 pole.2.2 dy,P.half_mask hs ht]
  have ne : P.start σ y ≠ P.start τ y := mt (P.bit_eq (P.owner_tag my).2).mp diff
  have s := P.start_inside my σ
  have t := P.start_inside my τ
  grind only

theorem Setup.pole_neighbor (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (db : P.collar i d b) (pole : P.pole σ d) :
    mask (P.half σ) b = (f B).1 ∧
    (P.moveEvent σ d b ↔ stamp (P.history σ b) 3) := by
  have db' := P.collar_pair hs db
  have b7 := (Ten.seven_edge db' (P.collar_avoid hs db)
    (P.collar_avoid hs (P.collar_symm db))).resolve_left pole.2.1
  have m := P.across_step hs go db pole.1 b7
  obtain ⟨d3,d4⟩ := not_or.mp (mt (P.mid_bit hs db).mp pole.2.2)
  have both : stamp (P.history σ b) 3 ∨ stamp (P.history σ b) 4 := by
    by_cases k : stamp (P.history σ b) 3
    · exact .inl k
    exact .inr ((Ten.middle_window db' (m.left 0 pole.1).2 d3 (mt m.gate.1 d3) k).resolve_left d4)
  refine ⟨(P.mid_bit hs (P.collar_symm db)).mp both,fun h => h.2.2.2,fun h => ?_⟩
  exact ⟨pole.1,Ten.last_window m.right db' b7 (m.right 3 h).1 d4 (mt m.gate.2 (m.right 3 h).1),d3,h⟩

theorem Setup.anti_slot (P : Setup G v x l f c) (hs : P.live σ)
    (db : P.collar i d b) (my : P.owner y = some i) (dy : (cut G v).edge d y)
    (yb : (cut G v).edge y b) (d0 : stamp (P.history σ d) 0)
    (ad : mask (P.half σ) d ≠ (f B).1) (bc : mask (P.half σ) b = (f B).1)
    (off : ¬ P.faith σ y) : P.slot σ b y := by
  have bd := P.collar_symm db
  have b1 : stamp (P.history σ b) 1 := by
    apply byContradiction
    intro n
    have h := (P.opening hs bd).2 ((P.opening hs bd).1.mpr ⟨(P.collar_pair hs db).1 0 d0,n⟩)
    obtain ⟨b2,hit⟩ := P.opposite_middle hs bd h d0 bc ad
    exact off ((P.third_reads hs my yb dy h b2 hit).symm.trans (P.pole_mark hs db.1 d0 ad dy))
  exact ⟨b1,((P.mid_bit hs bd).mpr bc).resolve_left ((P.collar_clock hs bd).sparse 1 b1).2,off⟩

end Xinghan.Joint
