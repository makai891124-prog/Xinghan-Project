import Circuit
import Interior

/-!
# 连续两步的支撑与随后两步的支撑必须在圈外相遇

只要求前一对与后一对各能沿自己两步的支撑走通。相交性来自禁子式，
交点落在中心邻域之外来自每步在圈上只改动一个点。
-/

namespace Xinghan.Fixed

open Xinghan.Reduction
open Xinghan.Shadow (Seat atSeat)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {u : V}

abbrev PairZone (w : Wheel G v x) (hs : Supports (cut G v) l) (z : State G v l) (u : V) :=
  Touched w z u ∨ Touched w (tick w hs z) u

theorem touched_rim_only (w : Wheel G v x) (bad : ¬ DoubleUse G v)
    (z : State G v l) (rim : G.edge v u) (hit : Touched w z u) :
    u = pos x (root w z) p := by
  obtain ⟨j,rfl⟩ := Interior.at_rim w (root w z) rim
  rw [(touched_seat w bad z j).mp hit]

theorem zone_on_rim (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l)
    (rim : G.edge v u) (hit : PairZone w hs z u) :
    u = pos x (root w z) p ∨ u = pos x (root w z) s := by
  rcases hit with a | b
  · exact .inl (touched_rim_only w bad z rim a)
  · have e := touched_rim_only w bad _ rim b
    rw [(tick_read w hs bad z).1] at e
    exact .inr e

theorem two_tick_ends (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    pos x (root w (tick w hs (tick w hs z))) p = pos x (root w z) q ∧
    pos x (root w (tick w hs (tick w hs z))) s = pos x (root w z) t := by
  rw [(tick_read w hs bad (tick w hs z)).1, (tick_read w hs bad z).1]
  have o : jump (jump (root w z)) = atSeat (root w z) q :=
    Shadow.reindex (root w z) s s
  rw [o]
  exact ⟨rfl,congrArg x (Shadow.reindex (root w z) q s)⟩

/-- 只需这两条具体的走法，无需预设后续其他时刻存在走法。 -/
theorem pair_overlap_at (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l)
    (first : Kempe.Walk (cut G v).edge (PairZone w hs z)
      (pos x (root w z) p) (pos x (root w z) s))
    (last : Kempe.Walk (cut G v).edge (PairZone w hs (tick w hs (tick w hs z)))
      (pos x (root w (tick w hs (tick w hs z))) p)
      (pos x (root w (tick w hs (tick w hs z))) s)) :
    ∃ u, ¬ G.edge v u ∧ PairZone w hs z u ∧ PairZone w hs (tick w hs (tick w hs z)) u := by
  let y := pos x (root w z)
  have h := w.view (root w z)
  have nd : [y p,y q,y r,y s,y t].Nodup := h.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨pq,pr,ps,pt⟩,⟨_,qs,qt⟩,⟨_,rt⟩,st,_⟩ := nd
  have nc := (five_noncrossing_both w.planar (h.spoke p) (h.spoke q) (h.spoke r)
    (h.spoke s) (h.spoke t) (h.ring p) (h.ring q) (h.ring r) (h.ring s)
    (h.ring t) pr ps qs qt rt).1
  obtain ⟨jq,jt⟩ := two_tick_ends w hs bad z
  rw [jq,jt] at last
  apply Classical.byContradiction
  intro none
  apply nc
  refine ⟨_,_,first,last,?_⟩
  intro i a b
  apply none
  refine ⟨i,?_,a,b⟩
  intro rim
  have right := zone_on_rim w hs bad _ rim b
  rw [jq,jt] at right
  rcases zone_on_rim w hs bad z rim a with ip|is' <;> rcases right with iq|it
  · exact pq (ip.symm.trans iq)
  · exact pt (ip.symm.trans it)
  · exact qs (iq.symm.trans is')
  · exact st (is'.symm.trans it)

theorem pair_overlap (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l)
    (join : ∀ y : State G v l, Kempe.Walk (cut G v).edge (PairZone w hs y)
      (pos x (root w y) p) (pos x (root w y) s)) :
    ∃ u, ¬ G.edge v u ∧ PairZone w hs z u ∧ PairZone w hs (tick w hs (tick w hs z)) u :=
  pair_overlap_at w hs bad z (join z) (join _)

end Xinghan.Fixed
