import ThirteenRawZero

/-!
# 双高端点相接时，第三时刻的 D 强迫对方行给出两个原始单位

两条长度三的窗口，分别在 4..6 与 6..8，确定内点时刻五的读数。
再利用初色与时刻八的对应，时刻二的读数与它相同。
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

theorem Setup.peak_lock (P : Setup G v x l f c) (hs : P.live σ) (go : P.out σ i ≠ σ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) (b7 : stamp (P.history σ b) 7)
    (a4 : stamp (P.history σ a) 4) (b3 : stamp (P.history σ b) 3) :
    equal25 (stamp (P.history σ y)) := by
  obtain ⟨ly,la⟩ := P.finite.2 _ _ ya
  have lb := (P.finite.2 _ _ by').1
  have oy := P.open_time hs ly
  have g := P.collar_clock hs ab
  have h := P.collar_clock hs (P.collar_symm ab)
  have b0 := (P.collar_pair hs ab).1 0 a0
  have b1 : ¬ stamp (P.history σ b) 1 := fun k => (h.sparse 1 k).2 b3
  have b2 := a_second h b0 b1 (Or.inl b3)
  have byne := P.time_ne hs by'
  have zy := P.seam_ends hs my go ly
  let Y := stamp (P.history σ y)
  have y2 : Y 2 ↔ Y 8 := by
    refine ⟨fun k => byContradiction fun no => ?_,fun k =>
      b_second oy ((seam_bit oy zy).mpr k) (fun h => byne 2 (b2.trans h.symm))⟩
    have cy := (zy.resolve_left (fun h => no h.2)).1
    have b9 := (h.sparse 7 b7).2
    have ba := not_not.mp (mt (h.notA 9).mpr (not_or.mpr ⟨b9,not_or.mpr ⟨b0,b1⟩⟩))
    have ny : P.history σ y 1 ≠ A := fun e => byne 1 (ba.trans e.symm)
    have yz : ¬ Y 0 := fun t => P.hist_ne hs ya 0 (Eq.trans t (Eq.symm a0))
    have nb : P.history σ y 1 ≠ B := fun t => yz ((oy 0 (by decide)).1.mp t)
    have nc : P.history σ y 1 ≠ C := fun t =>
      nomatch cy.symm.trans ((oy 0 (by decide)).2.mp t)
    have nd : ¬ stamp (P.history σ y) 1 :=
      fun t => (oy.gap 1 (by decide) t).1 k
    unfold stamp at nd
    cases e : P.history σ y 1 <;> grind only
  have y4 : ¬ Y 4 := fun t => P.hist_ne hs ya 4 (Eq.trans t (Eq.symm a4))
  have y7 : ¬ Y 7 := fun t => P.hist_ne hs by' 7 (Eq.trans b7 (Eq.symm t))
  have y56 : Y 5 ∨ Y 6 := by
    have z := open_cover (P.open_time hs lb) oy byne 4 (by decide)
    have b6 : ¬ stamp (P.history σ b) 6 := fun t => (h.sparse 6 t).1 b7
    exact (z.resolve_left (not_or.mpr ⟨(h.sparse 3 b3).1,
      not_or.mpr ⟨(h.sparse 3 b3).2,b6⟩⟩)).resolve_left y4
  have y68 : Y 6 ∨ Y 8 := by
    have z := open_cover (P.open_time hs la) oy (P.time_ne hs ((cut G v).symm ya)) 6 (by decide)
    have a7 := (P.collar_pair hs (P.collar_symm ab)).1 7 b7
    have q : Y 6 ∨ Y 7 ∨ Y 8 := z.resolve_left (not_or.mpr ⟨(g.sparse 4 a4).2,
      not_or.mpr ⟨a7,(P.collar_avoid hs ab).1⟩⟩)
    exact q.imp_right (fun x => x.resolve_left y7)
  exact y2.trans ⟨fun u => y56.resolve_right (fun t => (oy.gap 6 (by decide) t).2 u),
    fun u => y68.resolve_left (oy.gap 5 (by decide) u).1⟩

end Xinghan.Joint
