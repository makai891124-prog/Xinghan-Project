import TwelveOuterScale

/-! 三种中间分组对应的统一跳量界。 -/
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


theorem Setup.levels_jump (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (db : P.collar i d b) (my : P.owner y = some i)
    (dy : (cut G v).edge d y) (yb : (cut G v).edge y b)
    (d0 : stamp (P.history σ d) 0) (t0 : stamp (P.history τ d) 0)
    (flag : V → Prop) (ba : stamp (P.history σ b) 1 → ¬ flag b)
    (safe : P.moveEvent σ d b → ¬ flag b) :
    smallPair (6 * P.drift σ d b + P.firstLevel σ τ flag b y - P.firstLevel σ τ flag d y)
      (6 * P.drift τ d b + P.scale2 σ τ b y - P.scale2 σ τ d y) (unitOf (flag b)) := by
  have bd := P.collar_symm db
  have b0 := (P.collar_pair hs db).1 0 d0
  by_cases same : P.alignedAt σ d ∨ P.alignedAt τ d
  · have same' : P.alignedAt σ b ∨ P.alignedAt τ b :=
      same.imp (P.align_iff hs db).mp (P.align_iff ht db).mp
    have old : P.drift σ d b = 0 := by
      by_cases s : P.alignedAt σ d
      · simp [Setup.drift,s]
      exact P.turned_pole hs ht go' diff db my dy yb d0 t0 s (same.resolve_left s)
    have fresh : P.drift τ d b = 0 := by
      by_cases t : P.alignedAt τ d
      · simp [Setup.drift,t]
      exact P.turned_pole ht hs go (Ne.symm diff) db my dy yb t0 d0 t (same.resolve_right t)
    simp only [smallPair,Setup.firstLevel,Setup.scale2,same,same',ite_true,old,fresh,unitOf]
    split <;> omega
  obtain ⟨s,t⟩ := not_or.mp same
  have d7 : ¬ stamp (P.history σ d) 7 := fun e => s (iff_of_true d0 e)
  have t7 : ¬ stamp (P.history τ d) 7 := fun e => t (iff_of_true t0 e)
  have sb := mt (P.align_iff hs db).mpr s
  have tb := mt (P.align_iff ht db).mpr t
  simp only [Setup.firstLevel,Setup.scale2,d0,b0,s,t,sb,tb,or_false,ite_false,ite_true]
  by_cases high : mask (P.half σ) d = (f B).1
  · have high' := high
    rw [P.half_mask hs ht] at high'
    obtain ⟨j,k⟩ := P.high_bit hs db d0 high
    obtain ⟨j',k'⟩ := P.high_bit ht db t0 high'
    have no : ¬ P.pole σ d := fun h => h.2.2 high
    simp only [j,j',Int.mul_zero,Int.zero_add,no,ite_false]
    by_cases cover : mask (P.half σ) b = (f B).1
    · have cover' := cover
      rw [P.half_mask hs ht] at cover'
      simp only [k cover,k' cover',cover]
      exact pair_both ba (fun a => ((P.collar_clock hs bd).sparse 1 a).2)
    · have cover' := cover
      rw [P.half_mask hs ht] at cover'
      have b7 := (Ten.seven_edge (P.collar_pair hs db) (P.collar_avoid hs db)
        (P.collar_avoid hs bd)).resolve_left d7
      have z7 := (Ten.seven_edge (P.collar_pair ht db) (P.collar_avoid ht db)
        (P.collar_avoid ht bd)).resolve_left t7
      simp only [cover]
      exact pair_high ba (P.four_foot hs ht go go' diff db my dy yb d0 t0 b7 z7 cover)
        (P.four_foot ht hs go' go (Ne.symm diff) db my dy yb t0 d0 z7 b7 cover')
  · have high' := high
    rw [P.half_mask hs ht] at high'
    have pole : P.pole σ d := ⟨d0,d7,high⟩
    have pole' : P.pole τ d := ⟨t0,t7,high'⟩
    obtain ⟨a,j⟩ := P.low_bit hs go db pole
    obtain ⟨b',j'⟩ := P.low_bit ht go' db pole'
    obtain ⟨cov,ev⟩ := P.pole_neighbor hs go db pole
    have cov' := (P.pole_neighbor ht go' db pole').1
    have no : ¬ flag b := by
      intro h
      have k := (ev.mpr (byContradiction fun e => ba (a.mpr e) h))
      exact safe k h
    simp only [j,j',pole,ite_true,cov]
    exact pair_low no (P.mark_opposite hs ht diff db.1 dy my d0 pole') a b'
      (fun h => (P.anti_slot hs db my dy yb d0 high cov h).1)
      (fun h => (P.anti_slot ht db my dy yb t0 high' cov' h).1)

theorem Setup.scales_jump (P : Setup G v x l f c) (hs : P.live σ) (hs' : P.live (toggleAt i σ)) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (db : P.collar i d b) (my : P.owner y = some i)
    (dy : (cut G v).edge d y) (yb : (cut G v).edge y b)
    (d0 : stamp (P.history σ d) 0) (t0 : stamp (P.history τ d) 0) :
    smallPair (6 * P.drift σ d b + P.scale1 σ τ i b y - P.scale1 σ τ i d y)
      (6 * P.drift τ d b + P.scale2 σ τ b y - P.scale2 σ τ d y) (P.gateLoad σ i d b) := by
  have bd := P.collar_symm db
  have b0 := (P.collar_pair hs db).1 0 d0
  have da : ¬ P.dualHit σ i d := fun h => ((P.opening hs db).1.mp h.1).1 d0
  have ba : stamp (P.history σ b) 1 → ¬ P.dualHit σ i b :=
    fun a h => ((P.opening hs bd).1.mp h.1).2 a
  have cost : P.gateLoad σ i d b = unitOf (P.dualHit σ i b) := by
    simp [Setup.gateLoad,unitOf,da]
  rw [cost]
  exact P.levels_jump hs ht go go' diff db my dy yb d0 t0 (P.dualHit σ i) ba
    (fun k h => (P.lost_opening hs hs' bd k.2.2.2 k.2.1 d0).2 h.2)

end Xinghan.Joint
