import Fiber
import CycleBound

/-!
# 整圈的路径交叠
每五步统一还原一次色名。即使两份着色的路径可以任意改道，
相邻两次对齐的 BC 可用点的交集内，已经没有连接 q、s 的走法。
-/

namespace Xinghan.Fixed

open Xinghan.Reduction
open Xinghan.Shadow (Seat Ink Chart atSeat next raw tau)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Walk Two)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {o : Seat} {f : Ink → Color} {c : V → Color}

def lane (w : Wheel G v x) (z : State G v l) := Two z.val (ink w z B) (ink w z C)

/-- 保留一个固定的点集 r，允许其中有支路。单条路径也可取其点集。 -/
def active (w : Wheel G v x) (z : State G v l) (rgn : V → Prop) :=
  Walk (cut G v).edge rgn (pos x (root w z) q) (pos x (root w z) s) ∧
  ∀ u, rgn u → lane w z u

theorem force_neighbor {d : V → Color} {a b : Color} {i j : V}
    (p1 : c i ≠ c j) (p2 : d i ≠ d j) (hi : Two c a b i)
    (hj : Two c a b j) (hk : Two d a b j) (same : c i = d i) : c j = d j := by
  rcases hi with ha|hb
  · exact (hj.resolve_left (fun e => p1 (ha.trans e.symm))).trans
      (hk.resolve_left (fun e => p2 (same.symm.trans (ha.trans e.symm)))).symm
  · exact (hj.resolve_right (fun e => p1 (hb.trans e.symm))).trans
      (hk.resolve_right (fun e => p2 (same.symm.trans (hb.trans e.symm)))).symm

/-- 若一条走法新旧均可用，首点固定迫使沿路逐点同色。 -/
theorem force_walk {d : V → Color} {a b : Color} {u k : V}
    (hc : Good G v c) (hd : Good G v d)
    (eq : c u = d u)
    (walk : Walk (cut G v).edge (fun i => Two c a b i ∧ Two d a b i) u k) :
    c k = d k ∧
    Link (fun i j => (cut G v).edge i j ∧ c i = d i ∧ c j = d j) c a b u k := by
  induction walk with
  | start h => exact ⟨eq,.start h.1⟩
  | step old e h ih =>
    have edge := undirect e
    have same := force_neighbor (hc _ _ edge) (hd _ _ edge) old.ends.1 h.1 h.2 ih.1
    exact ⟨same,ih.2.step (.inl ⟨edge,ih.1,same⟩) h.1⟩

theorem no_joint_route (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    ¬ Walk (cut G v).edge (fun u => lane w z u ∧ lane w (aligned w hs bad z) u)
      (pos x (root w z) q) (pos x (root w z) s) := by
  intro path
  let d := aligned w hs bad z
  have same : d.val ∘ x = z.val ∘ x := aligned_rim w hs bad z
  have names := ((Return.same_chart_iff w bad d z).mp same).2
  unfold lane at path
  change ink w (aligned w hs bad z) = ink w z at names
  rw [names] at path
  have rimEq (j) : z.val (pos x (root w z) j) = d.val (pos x (root w z) j) :=
    (congrFun same _).symm
  have fixed := (force_walk z.property.1 d.property.1 (rimEq q) path).2
  obtain ⟨u,_,_,_,_,diff,old⟩ := aligned_every w hs bad z (fun _ _ h => h.1) fixed
  apply diff
  change d.val u = z.val u
  cases old with
  | start => exact (rimEq s).symm
  | step _ e _ => exact e.elim (fun h => h.2.2.symm) (fun h => h.2.1.symm)

theorem apart (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) (rgn : V → Prop) :
    active w z rgn → ¬ active w (aligned w hs bad z) rgn := by
  intro old new
  exact no_joint_route w hs bad z
    (stay_inside old.1 (fun u path => ⟨old.2 u path.ends,new.2 u path.ends⟩))

/-- 新路要补入旧集合外的点，旧路也必须至少丢掉一个可用点。
    允许新旧路有共同的必经点。 -/
theorem two_way_diff (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    (∃ u, lane w z u ∧ ¬ lane w (aligned w hs bad z) u) ∧
    (∃ u, lane w (aligned w hs bad z) u ∧ ¬ lane w z u) := by
  let d := aligned w hs bad z
  have same : root w d = root w z :=
    ((Return.same_chart_iff w bad d z).mp (aligned_rim w hs bad z)).1
  have new : Walk (cut G v).edge (lane w d) (pos x (root w z) q) (pos x (root w z) s) :=
    same ▸ old_route w bad d
  constructor
  · apply Classical.byContradiction
    intro none
    exact no_joint_route w hs bad z
      (stay_inside (old_route w bad z) (fun i h => ⟨h.ends,
        Classical.byContradiction (fun k => none ⟨i,h.ends,k⟩)⟩))
  · apply Classical.byContradiction
    intro none
    exact no_joint_route w hs bad z
      (stay_inside new (fun i h => ⟨Classical.byContradiction
        (fun k => none ⟨i,h.ends,k⟩),h.ends⟩))

end Xinghan.Fixed
