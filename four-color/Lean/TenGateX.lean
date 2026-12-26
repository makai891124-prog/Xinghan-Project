import SixIndex

/-!
# 两块中跨第一位的二色分量

五步受阻时，支撑内的每个横向分量必有路抵达五圈。
这里不区分入口数和对边表长，也不要求先有非零净量。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two Link Walk switchAt)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit Stuck5 Good)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)}

def Setup.crossPinned (_P : Setup G v x l f c) (d : V → Color) : Prop :=
  ∀ (a b : Color), a.1 ≠ b.1 → ∀ u ∈ l, Two d a b u → ∃ j, Link (cut G v).edge d a b u (x j)

theorem Setup.cross_pinned_iff (P : Setup G v x l f c) {d : V → Color} (hd : Good G v d) :
    P.crossPinned d ↔ ∀ z, Actual (cut G v).edge (lanePin x l) d z → mask d = mask z := by
  constructor
  · rintro pins _ ⟨_,u,p,q,_,inside,free,rfl⟩
    apply (switch_projection_iff (cut G v).edge .fst inside).mpr
    apply byContradiction
    intro dif
    have mem := Fixed.laneSupport x l u (free _ (.start inside))
    obtain ⟨j,path⟩ := pins p q dif u mem inside
    exact free _ path (.inr ⟨j,rfl⟩)
  · intro eq p q dif u mem inside
    apply byContradiction
    intro no
    have free (z) (path : Link (cut G v).edge d p q u z) : ¬ lanePin x l z := by
      have table : z ∈ l := by
        induction path with
        | start => exact mem
        | step _ edge _ _ =>
          exact edge.elim (fun e => (P.finite.2 _ _ e).2) (fun e => (P.finite.2 _ _ e).1)
      rintro (off|⟨j,rfl⟩)
      · exact off table
      · exact no ⟨j,path⟩
    have ne : p ≠ q := fun h => dif (congrArg Prod.fst h)
    exact dif ((switch_projection_iff (cut G v).edge .fst inside).mp
      (eq _ ⟨hd,u,p,q,ne,inside,free,rfl⟩))

theorem Setup.stuck_pinned (P : Setup G v x l f c) {d : V → Color} (hd : Good G v d)
    (same : Same (lanePin x l) c d) (jam : Stuck5 G v x f d) : P.crossPinned d := by
  obtain ⟨m,n,two⟩ := P.masks
  have alt : TwoMasks (cut G v).edge (lanePin x l) d m n :=
    fun _ hz sz => two _ hz (fun j h => (sz j h).trans (same j h))
  apply (P.cross_pinned_iff hd).mpr
  intro z step
  exact byContradiction fun diff => Twin.endpoint_clear P.wheel P.finite
    (Twin.chart_of_same P.chart same) P.pair alt step diff jam

theorem Setup.start_pinned (P : Setup G v x l f c) (hs : P.live σ) :
    P.crossPinned (P.start σ) := by
  have s := valid (pin := lanePin x l) P.proper σ
  exact P.stuck_pinned s.1 s.2.1 hs.1

theorem Setup.half_pinned (P : Setup G v x l f c) (hs : P.live σ) :
    P.crossPinned (P.half σ) := by
  obtain ⟨hd,sd,_⟩ := P.half_other hs
  exact P.stuck_pinned hd sd hs.2

end Xinghan.Joint
