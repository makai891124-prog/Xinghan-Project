import TenWeight
import TenParts
import TenPatch

/-!
# 十步轨迹的整数边权

在一个面上任选三点时刻集作基准。两个局部重心差恰好给出第三条有向边的权。
面上总和严格为零，五圈上则每条边都是二。
-/

namespace Xinghan.Ten

open Classical
open Xinghan.Shadow (Seat)
variable {U V W : Stamp} {j : Time}

theorem reverse_pair (h : Pair U V) : Pair V U :=
  ⟨fun i v u => h.1 i u v,fun i => (h.2 i).symm⟩

theorem opposite_edge {P Q : TenLocal.Part}
    (hp : P.Valid) (hq : Q.Valid)
    (u : ∀ i : Time, U (j+i) ↔ P.site (i.val : Int))
    (v : ∀ i : Time, V (j+i) ↔ Q.site (i.val : Int))
    (adj : Pair U V) : winding U V = Q.a - P.a := by
  obtain ⟨dis,cover⟩ := to_local hp u v adj
  have left := part_height hp u
  have right := part_height hq v
  rw [winding,part_long hp u (part_size hp u),part_long hq v (part_size hq v)]
  exact (weight_mod _ _ (d := height V - height U) (e := Q.a - P.a) (by omega)).trans
    (TenLocal.local_lift hp hq dis cover)

theorem pivot_flat (h : Triangle U V W) (big : card U = 3) :
    winding U V + winding V W + winding W U = 0 := by
  obtain ⟨sp,sv,sw,uv,vw,wu⟩ := h
  obtain ⟨i,tri⟩ := sp.triad (Nat.le_of_eq big.symm)
  obtain ⟨P,hp,v⟩ := to_part tri sv uv
  obtain ⟨Q,hq,w⟩ := to_part tri sw (reverse_pair wu)
  rw [edge_from_triad tri hp v,opposite_edge hp hq v w vw,winding_reverse W U,
    edge_from_triad tri hq w]
  omega

theorem cycle_face (h : Triangle U V W) : Triangle V W U :=
  ⟨h.2.1,h.2.2.1,h.1,h.2.2.2.2.1,h.2.2.2.2.2,h.2.2.2.1⟩

theorem face_zero (h : Triangle U V W) :
    winding U V + winding V W + winding W U = 0 := by
  rcases h.triple with a|a|a
  · exact pivot_flat h a
  · have := pivot_flat (cycle_face h) a
    omega
  · have := pivot_flat (cycle_face (cycle_face h)) a
    omega

theorem integer_lift : Lift winding :=
  ⟨winding_reverse,fun _ _ _ => face_zero,rim_winding⟩

end Xinghan.Ten
