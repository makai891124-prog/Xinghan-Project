import ThirteenLocalEnd
import ThirteenFourSigns

/-!
# 低端点的精确读数

对同时不同侧且 D 端半程落在 AD 的面，异侧原项由两个布尔位唯一决定。
两行的第一位互反，第二位相等。这就给出绝对值恰为一的结论。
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


open Xinghan.Ten (Stamp)

/-- V 在时刻 4 读到 D。只用三扇窗口、相邻不重色和两处间隔。 -/
theorem low_four_exact {U V Y : Stamp}
    (u2 : ¬ U 2) (u3 : ¬ U 3) (u4 : ¬ U 4)
    (v1 : V 1) (v4 : V 4) (v5 : ¬ V 5)
    (mark : dimAt Y ↔ ¬ Y 2)
    (y1 : ¬ Y 1) (y4 : ¬ Y 4) (y7 : ¬ Y 7)
    (y3 : Y 3 → ¬ Y 5) (y5 : Y 5 → ¬ Y 6)
    (y6 : Y 6 → ¬ Y 8) (c : U 6 ∨ Y 6 ∨ Y 8)
    (f : U 5 → ¬ Y 5) (g : U 6 → ¬ Y 6)
    (a : U 5 ∨ Y 3 ∨ Y 5) (b : U 5 ∨ U 6 ∨ Y 5 ∨ Y 6) :
    passNumber U Y - passNumber V Y = unitOf (dimAt Y ↔ Y 8) - unitOf (U 5) := by
  unfold dimAt at *
  simp only [passNumber,winPulse,unitOf,u2,u3,u4,v1,v4,v5,y1,y4,y7,not_false_eq_true,
    ite_true,ite_false]
  by_cases p : U 5 <;> by_cases q : Y 8 <;> grind only

theorem Setup.pole_pass (P : Setup G v x l f c)
    (hs : P.live σ) (go : P.out σ i ≠ σ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (off : ¬ P.alignedAt σ a) (a0 : stamp (P.history σ a) 0)
    (low : ¬ dimAt (stamp (P.history σ a))) :
    P.oppPass σ a b y = unitOf (dimAt (stamp (P.history σ y)) ↔ stamp (P.history σ y) 8) -
      unitOf (stamp (P.history σ a) 5) := by
  have ba := P.collar_symm ab
  obtain ⟨ly,la⟩ := P.finite.2 _ _ ya
  have lb := (P.finite.2 _ _ by').1
  have a7 : ¬ stamp (P.history σ a) 7 := fun h => off (iff_of_true a0 h)
  have b7 := (Ten.seven_edge (P.collar_pair hs ab)
    (P.collar_avoid hs ab) (P.collar_avoid hs ba)).resolve_left a7
  have pole : P.pole σ a := ⟨a0,a7,mt (P.mid_bit hs ab).mpr low⟩
  obtain ⟨bc,ev⟩ := P.pole_neighbor hs go ab pole
  have g := (P.collar_clock hs ab).sparse
  have h := (P.collar_clock hs ba).sparse
  by_cases b3 : stamp (P.history σ b) 3
  · have no : ¬ stamp (P.history σ b) 1 := fun k => (h 1 k).2 b3
    have a5 : ¬ stamp (P.history σ a) 5 := fun k => (g 5 k).1 (ev.mpr b3).2.1
    obtain ⟨e,m,_⟩ := (P.mark_profile hs go ab my ya by' a0 b7).1 no
    simp [e,unitOf,(m low).2.2,a5]
  have b4 := ((P.mid_bit hs ba).mpr bc).resolve_left b3
  have b1 := (P.low_bit hs go ab pole).1.mpr b3
  have b5 := (h 4 b4).1
  have oy := P.open_time hs ly
  have rep := P.seam_ends hs my go ly
  rw [Setup.oppPass,ite_eq_right off,pass_number (P.open_time hs la) oy rep,
    pass_number (P.open_time hs lb) oy rep]
  have mark := (P.fifth_bc hs ly).symm.trans
    (P.pole_mark hs ab.1 a0 pole.2.2 ((cut G v).symm ya))
  let U := stamp (P.history σ a)
  let Y := stamp (P.history σ y)
  obtain ⟨a3,a4⟩ := not_or.mp low
  have dis (k) (e : U k) : ¬ Y k := fun t => P.hist_ne hs ya k (Eq.trans t (Eq.symm e))
  have miss (k) (e : stamp (P.history σ b) k) : ¬ Y k :=
    fun t => P.hist_ne hs by' k (Eq.trans e (Eq.symm t))
  have y4 := miss 4 b4
  have y7 := miss 7 b7
  apply low_four_exact (g 0 a0).2 a3 a4 b1 b4 b5 mark (miss 1 b1) y4 y7
    (fun a => (oy.gap 3 (by decide) a).2) (fun a => (oy.gap 5 (by decide) a).1)
    (fun a => (oy.gap 6 (by decide) a).2) _ (dis 5) (dis 6)
  · have m : (U 3 ∨ U 4 ∨ U 5) ∨ Y 3 ∨ Y 4 ∨ Y 5 :=
      open_cover (P.open_time hs la) oy (P.time_ne hs ((cut G v).symm ya)) 3 (by decide)
    change U 5 ∨ Y 3 ∨ Y 5
    change ¬ U 3 at a3
    change ¬ U 4 at a4
    grind only
  · have m : (U 4 ∨ U 5 ∨ U 6) ∨ Y 4 ∨ Y 5 ∨ Y 6 :=
      open_cover (P.open_time hs la) oy (P.time_ne hs ((cut G v).symm ya)) 4 (by decide)
    change U 5 ∨ U 6 ∨ Y 5 ∨ Y 6
    change ¬ U 4 at a4
    grind only
  · have m : (U 6 ∨ U 7 ∨ U 8) ∨ Y 6 ∨ Y 7 ∨ Y 8 :=
      open_cover (P.open_time hs la) oy (P.time_ne hs ((cut G v).symm ya)) 6 (by decide)
    have a8 : ¬ U 8 := (P.collar_avoid hs ab).1
    change ¬ U 7 at a7
    change U 6 ∨ Y 6 ∨ Y 8
    grind only

end Xinghan.Joint
