import ReturnMap

/-!
# 两个五步段末次命中的共同支撑

第 4 步之前的 AC 子图，正是对齐色名后第 5 时刻的 AD 子图。
因此只要知道该段落点的第一位读数，就能从固定的根找回整块命中集合。
首段由两张读数和必换块确定，次段由十步回到原块确定。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut Supports)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 lanePin runRole runHit run5 back5 paletteAt turn pos)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u : V}
  {σ τ : Bits G v x l c}

theorem Setup.half_other (P : Setup G v x l f c) (hs : P.live σ) :
    Fixed.Good G v (P.half σ) ∧ Same (lanePin x l) c (P.half σ) ∧
      mask (P.half σ) ≠ mask c := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch hs.1
  obtain ⟨i,_,ne⟩ := (Twin.endpoint_loss P.wheel P.finite s.1 ch P.pair hs.1).1
  exact ⟨hd,fun j h => (sd j h).trans (s.2.1 j h),
    fun eq => ne (congrFun (eq.trans s.2.2.symm) i)⟩

theorem Setup.half_mask (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ) :
    mask (P.half σ) = mask (P.half τ) := by
  obtain ⟨m,n,two⟩ := P.masks
  obtain ⟨ps,ss,ns⟩ := P.half_other hs
  obtain ⟨pt,st,nt⟩ := P.half_other ht
  rcases two c P.proper (fun _ _ => rfl) with e|e
  · exact ((two _ ps ss).resolve_left (fun a => ns (a.trans e.symm))).trans
      ((two _ pt st).resolve_left (fun a => nt (a.trans e.symm))).symm
  · exact ((two _ ps ss).resolve_right (fun a => ns (a.trans e.symm))).trans
      ((two _ pt st).resolve_right (fun a => nt (a.trans e.symm))).symm

theorem last_change_side {i j : Ink} {p : Prop} (step : Roles.Step i j p) :
    (i = A ∨ i = C) ↔ ¬ (j = B ∨ j = C) := by
  by_cases h : p
  · rcases Roles.touched step h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · have eq : j = Shadow.rev i := by simpa [Roles.Step,h] using step
    cases i <;> simp [eq,Shadow.rev]

theorem last_ad (w : Wheel G v x) (hc : Good G v c) (ch : Chart (c ∘ x) Seat.p f)
    (pair : (f B).1 = (f C).1) (jam : Stuck5 G v x f c) (m : u ∈ l) :
    Two (run5 G v x f c 4) (paletteAt f 4 A) (paletteAt f 4 C) u ↔
      mask (back5 G v x f c l) u ≠ (f B).1 := by
  have at4 := jam.chart w hc ch (n := 4) (by decide)
  have bc (j : Ink) : (f j).1 = (f B).1 ↔ j = B ∨ j = C := by
    constructor
    · intro eq
      exact (Fixed.two_in_one_bit (f B) (f C) (f j) (fun h => nomatch ch.separate h) pair eq).imp
        (fun h => ch.separate h) (fun h => ch.separate h)
    · rintro (rfl|rfl)
      · rfl
      · exact pair.symm
  have side := last_change_side (Fixed.role5_step w hc ch jam u 4 (by decide))
  unfold Two mask
  rw [← Fixed.role5_spec w hc ch jam 4 (by decide) u,back5,ite_eq_left m]
  exact (Iff.intro (Or.imp (fun h => at4.separate h) (fun h => at4.separate h))
    (Or.imp (congrArg _) (congrArg _))).trans (side.trans (not_congr (bc _).symm))

theorem last_support (w : Wheel G v x) (fin : Supports (cut G v) l) (hc : Good G v c)
    (ch : Chart (c ∘ x) Seat.p f) (pair : (f B).1 = (f C).1) (jam : Stuck5 G v x f c) :
    runHit G v x f c 4 u ↔
    Walk (cut G v).edge (fun z => z ∈ l ∧ mask (back5 G v x f c l) z ≠ (f B).1)
      (pos x (turn 4) Seat.p) u := by
  constructor
  · intro hit
    apply Fixed.stay_inside hit
    intro z path
    have m := Fixed.block_in_table w fin (o := turn 4) (f := paletteAt f 4) path
    exact ⟨m,(last_ad w hc ch pair jam m).mp path.ends⟩
  · intro path
    exact Fixed.stay_inside path (fun _ q => (last_ad w hc ch pair jam q.ends.1).mpr q.ends.2)

theorem Setup.half_hit (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ) (_m : u ∈ l) :
    runHit G v x f (P.start σ) 4 u ↔ runHit G v x f (P.start τ) 4 u := by
  have s := valid (pin := lanePin x l) P.proper σ
  have t := valid (pin := lanePin x l) P.proper τ
  have eq : mask (back5 G v x f (P.start σ) l) = mask (back5 G v x f (P.start τ) l) :=
    P.half_mask hs ht
  rw [last_support (c := P.start σ) P.wheel P.finite s.1 (Twin.chart_of_same P.chart s.2.1) P.pair hs.1,
    last_support (c := P.start τ) P.wheel P.finite t.1 (Twin.chart_of_same P.chart t.2.1) P.pair ht.1,eq]

theorem Setup.last_hit (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ) (_m : u ∈ l) :
    runHit G v x f (P.half σ) 4 u ↔ runHit G v x f (P.half τ) 4 u := by
  obtain ⟨ps,ss,_⟩ := P.half_other hs
  obtain ⟨pt,st,_⟩ := P.half_other ht
  have eq : mask (back5 G v x f (P.half σ) l) = mask (back5 G v x f (P.half τ) l) :=
    (P.return_cell hs).2.2.trans (P.return_cell ht).2.2.symm
  rw [last_support P.wheel P.finite ps (Twin.chart_of_same P.chart ss) P.pair hs.2,
    last_support P.wheel P.finite pt (Twin.chart_of_same P.chart st) P.pair ht.2,eq]

end Xinghan.Joint
