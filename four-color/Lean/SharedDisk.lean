import SharedLocal
import SharedLink
import SharedBridge

/-!
# 从第五时刻的局部路径回到第二时刻

相邻三角面使用同一个顶点。若某四边表非零，四角都挡在时刻 3
的根分量外。邻点在面表中相连，因而这个分量的闭邻域也不受该步影响。
第五时刻的一条局部 BC 路于是成为第二时刻的 AC 路，与相反的命中记录矛盾。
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

variable {u z : V}

/-- 没有第四次命中时，时刻 5 属于 BC 的点在时刻 2 属于 AC。 -/
theorem Setup.pull_two (P : Setup G v x l f c) (hs : P.live σ) (m : u ∈ l)
    (bc : mask (P.half σ) u = (f B).1) (miss : ¬ runHit G v x f (P.start σ) 3 u) :
    AC (P.history σ u 2) := by
  have ok := valid (pin := lanePin x l) P.proper σ
  have st := Fixed.role5_step P.wheel ok.1 (Twin.chart_of_same P.chart ok.2.1) hs.1 u 2 (by decide)
  have r : Roles.Step (P.history σ u 2) (P.history σ u 3)
      (runHit G v x f (P.start σ) 2 u) := st
  have next := P.step_three hs u
  rw [Roles.Step,ite_eq_right miss] at next
  have color := Fixed.two_in_one_bit (f B) (f C) (P.half σ u)
    (fun h => nomatch P.chart.separate h) P.pair bc
  rw [← P.five_color_at hs m] at color
  have side := mt (last_change_side (P.step_four hs m)).mp
    (not_not.mpr (color.imp (fun h => P.chart.separate h) (fun h => P.chart.separate h)))
  apply (last_change_side r).mpr
  rintro (h|h) <;> rw [h] at next
  · exact side (.inr next)
  · exact side (.inl next)

theorem Setup.local_bridge (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e)
    (div : P.divided σ a b d e) : Reach (P.localEdge i) (P.half σ) a d := by
  obtain ⟨_,ad,be,ne,miss⟩ := P.split_masks hs surface R div
  refine (P.hex_local surface R (P.half σ) ad be ne).resolve_right ?_
  intro path
  apply miss
  clear miss be div ne R
  induction path with
  | start => exact here _ _ _
  | step walk edge _ ih =>
    exact ih.step (edge.imp (fun h => ⟨h.1.1,h.2⟩) (fun h => ⟨h.1.1,h.2⟩)) trivial

theorem Setup.follow_two (P : Setup G v x l f c) (hs : P.live σ)
    (off : ∀ t, P.nearby i t → ¬ runHit G v x f (P.start σ) 3 t)
    (way : Reach (P.localEdge i) (P.half σ) u z)
    (bc : mask (P.half σ) u = (f B).1) (hit : P.hitTwo σ u) : P.hitTwo σ z := by
  induction way with
  | start => exact hit
  | step path edge _ ih =>
    have adj := edge.elim (fun h => h.1.1) (fun h => (cut G v).symm h.1.1)
    have near := edge.elim (fun h => h.1.2.2) (fun h => h.1.2.1)
    have same := edge.elim (fun h => h.2) (fun h => h.2.symm)
    have ac := P.pull_two hs (P.finite.2 _ _ adj).2
      (((mask_along path).trans same).symm.trans bc) (off _ near)
    exact P.adj_hits hs 2 (by decide) adj ac ih

/-- 任何非零四边表都要求第四次交换进入闭邻域。 -/
theorem Setup.must_enter (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e)
    (div : P.divided σ a b d e) :
    ∃ u, P.nearby i u ∧ runHit G v x f (P.start σ) 3 u := by
  apply byContradiction
  intro no
  have off (u) (m : P.nearby i u) : ¬ runHit G v x f (P.start σ) 3 u :=
    fun h => no ⟨u,m,h⟩
  have way := P.local_bridge hs surface R div
  obtain ⟨bc,ad,_⟩ := P.split_masks hs surface R div
  have same : P.hitTwo σ a ↔ P.hitTwo σ d :=
    ⟨P.follow_two hs off way bc,P.follow_two hs off (Reduction.reverse_walk way) (ad.symm.trans bc)⟩
  obtain ⟨ab,_,de,_⟩ := P.ring_edges surface R
  have hit : (P.half σ a = f C) ↔ (P.half σ d = f C) :=
    (P.early_hit hs ab div.1).symm.trans (same.trans (P.early_hit hs de div.2.2.1))
  have ca := P.mid_three hs ab
  have cd := P.mid_three hs de
  rcases div.2.2.2.2.1 with ⟨m,n⟩|⟨m,n⟩
  · exact nomatch P.chart.separate ((hit.mp (ca.1.mp m)).symm.trans (cd.2.mp n))
  · exact nomatch P.chart.separate ((hit.mpr (cd.1.mp n)).symm.trans (ca.2.mp m))

theorem Setup.disk_zero (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (sq : P.square fs i) : P.net fs σ i = 0 := by
  apply byContradiction
  intro nz
  obtain ⟨a,b,d,e,R,div⟩ := P.ring_orient hs surface sq nz
  obtain ⟨z,m,hit⟩ := P.must_enter hs surface R div
  rcases m with m|⟨u,m,edge⟩
  · exact P.no_entry hs surface links R div m hit
  · exact P.no_entry_neighbor hs surface links R div m edge hit

theorem Setup.disk_cross (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (hs : P.live σ) (one : (P.square fs i ∧ P.live (toggleAt j σ)) ∨
      (P.square fs j ∧ P.live (toggleAt i σ))) : P.crossNet fs σ i j = 0 := by
  rcases one with ⟨sq,ht⟩|⟨sq,ht⟩ <;>
    simp [Setup.crossNet,P.disk_zero hs surface links sq,P.disk_zero ht surface links sq]

theorem Setup.disk_exit (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (sq : ∀ k ∈ P.bc, P.square fs k)
    (s : Bits G v x l c) : P.exitAt s := by
  apply P.exit_of_dead
  intro hs
  have zero : (P.bc.map (P.net fs s)).sum = 0 :=
    SignCube.sum_zero (fun k m => P.disk_zero hs surface links (sq k m))
  rw [P.net_sum hs surface] at zero
  contradiction

end Xinghan.Joint
