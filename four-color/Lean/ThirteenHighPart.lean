import ThirteenPeakPair

/-!
# 单行读数中留在双高端点处的部分

从该行异侧读数中消去极点扇区的差。无需对方行，单行即可给出带符号和。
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

noncomputable def Setup.highPart (P : Setup G v x l f c)
    (σ : Bits G v x l c) (y a b : V) : Int :=
  if dimAt (stamp (P.history σ a)) ∧ dimAt (stamp (P.history σ b))
  then P.oppPass σ a b y else 0

noncomputable def Setup.lowField (P : Setup G v x l f c)
    (σ : Bits G v x l c) (u y : V) : Int :=
  if P.pole σ u then unitOf (¬ P.faith σ y) - unitOf (stamp (P.history σ u) 5) else 0

theorem Setup.low_stay (P : Setup G v x l f c)
    (hs : P.live σ) (go : P.out σ i ≠ σ i)
    (uy : (cut G v).edge u y) (yz : (cut G v).edge y z) (zu : (cut G v).edge z u)
    (off : P.owner u ≠ some i) (my : P.owner y = some i) (mz : P.owner z = some i) :
    P.lowField σ u y = P.lowField σ u z := by
  have ad : mask c u ≠ (f B).1 := fun k => off (P.owners_along my ((cut G v).symm uy) k)
  unfold Setup.lowField
  split
  next h => rw [P.pole_transfer hs go ad h my mz uy ((cut G v).symm zu) ((cut G v).symm yz)]
  rfl

theorem Setup.low_faith (P : Setup G v x l f c)
    (hs : P.live σ) (go : P.out σ i ≠ σ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (pole : P.pole σ a) :
    (dimAt (stamp (P.history σ y)) ↔ stamp (P.history σ y) 8) ↔ ¬ P.faith σ y := by
  have m := (P.finite.2 _ _ ya).1
  have u := (P.fifth_bc hs m).symm.trans
    (P.pole_mark hs ab.1 pole.1 pole.2.2 ((cut G v).symm ya))
  have e := P.seam_ends hs my go m
  have v := seam_bit (P.open_time hs m) e
  have q : P.start σ y = f C ↔ P.history σ y 0 = C := by
    rw [← show f (P.history σ y 0) = P.start σ y from P.history_ink hs 0 (by decide) y]
    exact ⟨fun x => P.chart.separate x,congrArg f⟩
  unfold Setup.faith dimAt
  rw [q,u,← v]
  grind only

theorem Setup.share_front (P : Setup G v x l f c)
    (hs : P.live σ) (go : P.out σ i ≠ σ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y)
    (a0 : stamp (P.history σ a) 0) :
    P.oppPass σ a b y =
      P.highPart σ y a b + P.lowField σ a y - P.lowField σ b y := by
  have bn : ¬ P.pole σ b := fun k => (P.collar_pair hs ab).1 0 a0 k.1
  unfold Setup.highPart Setup.lowField
  rw [ite_eq_right bn]
  by_cases hi : dimAt (stamp (P.history σ a))
  · have n : ¬ P.pole σ a := fun k => k.2.2 ((P.mid_bit hs ab).mp hi)
    by_cases top : dimAt (stamp (P.history σ b))
    · simp [hi,top,n]
    simp [top,n,P.dim_gap hs go ab my ya by' a0 hi top]
  by_cases h : P.alignedAt σ a
  · have n : ¬ P.pole σ a := fun k => k.2.1 (h.mp a0)
    simp [Setup.oppPass,h,n,hi]
  have pole : P.pole σ a := ⟨a0,fun t => h (iff_of_true a0 t),mt (P.mid_bit hs ab).mpr hi⟩
  rw [P.pole_pass hs go ab my ya by' h a0 hi,P.low_faith hs go ab my ya pole]
  simp [hi,pole]

theorem Setup.pass_skew (P : Setup G v x l f c) (hs : P.live σ)
    (ab : P.collar i a b) (y : V) : P.oppPass σ b a y = -P.oppPass σ a b y := by
  simp only [Setup.oppPass,P.align_iff hs ab]
  split <;> omega

theorem Setup.high_skew (P : Setup G v x l f c) (hs : P.live σ)
    (ab : P.collar i a b) (y : V) : P.highPart σ y b a = -P.highPart σ y a b := by
  simp only [Setup.highPart,P.pass_skew hs ab,and_comm]
  split <;> omega

theorem Setup.share_face (P : Setup G v x l f c)
    (hs : P.live σ) (go : P.out σ i ≠ σ i)
    (ab : P.collar i a b) (my : P.owner y = some i)
    (ya : (cut G v).edge y a) (by' : (cut G v).edge b y) :
    P.oppPass σ a b y =
      P.highPart σ y a b + P.lowField σ a y - P.lowField σ b y := by
  rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs (P.collar_symm ab)) with h|h
  · exact P.share_front hs go ab my ya by' h
  have n := P.share_front hs go (P.collar_symm ab) my ((cut G v).symm by') ((cut G v).symm ya) h
  rw [P.pass_skew hs ab,P.high_skew hs ab] at n
  omega

end Xinghan.Joint
