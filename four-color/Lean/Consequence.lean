import Residue
import Overlap
import LowerCount
import Return

/-!
# 从同一图的换色分量推出交叠与计数
量词从任一完整着色开始。所有路径、点、图边一直在同一个删点图中。
-/

namespace Xinghan.Fixed

open Xinghan.Reduction
open Xinghan.Shadow (Seat Ink Chart atSeat next raw tau)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Walk Two)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {o : Seat} {f : Ink → Color} {c : V → Color}

theorem stay_inside {E : V → V → Prop} {P Q : V → Prop} {a b : V}
    (path : Walk E P a b) (incl : ∀ j, Walk E P a j → Q j) : Walk E Q a b := by
  induction path with
  | start ha => exact .start (incl _ (.start ha))
  | step path e hi ih => exact ih.step e (incl _ (path.step e hi))

theorem zone_join (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    Walk (cut G v).edge (PairZone w hs z) (pos x (root w z) p) (pos x (root w z) s) := by
  obtain ⟨y,u,e,hy,hu,_⟩ := seam w hs bad z (fun _ _ e => e) (old_route w bad z)
  have a : Walk (cut G v).edge (PairZone w hs z) (pos x (root w z) p) u :=
    stay_inside hu (fun _ h => .inl h)
  have b : Walk (cut G v).edge (PairZone w hs z) (pos x (root w (tick w hs z)) p) y :=
    stay_inside hy (fun _ h => .inr h)
  rw [(tick_read w hs bad z).1] at b
  exact (a.step e.symm b.ends).append (reverse_walk b)

/-- 任意连续四步，前两步所换的点与后两步所换的点必有共同的圈外顶点。 -/
theorem overlap (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    ∃ u, ¬ G.edge v u ∧ PairZone w hs z u ∧ PairZone w hs (tick w hs (tick w hs z)) u :=
  pair_overlap w hs bad z (zone_join w hs bad)

/-- 可按实际成员关系检验，不能把五次交换视作五个互不干扰的操作。 -/
theorem win_of_separation (w : Wheel G v x) (hs : Supports (cut G v) l)
    (z : State G v l)
    (sep : ∀ u, ¬ G.edge v u → PairZone w hs z u →
      ¬ PairZone w hs (tick w hs (tick w hs z)) u) : DoubleUse G v := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨u,e,h,k⟩ := overlap w hs bad z
  exact sep u e h k

theorem count_obstruction (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) {all : List (State G v l)}
    (nd : all.Nodup) (total : ∀ z, z ∈ all) (z : State G v l) :
    120 ∣ all.length ∧ 240 ≤ all.length :=
  ⟨divisible w hs bad nd total,lower_count w hs bad nd total z (second w hs bad)⟩

theorem win_of_small (w : Wheel G v x) (hs : Supports (cut G v) l)
    {all : List (State G v l)}
    (nd : all.Nodup) (total : ∀ z, z ∈ all) (n : 0 < all.length) (low : all.length < 240) :
    DoubleUse G v := by
  apply Classical.byContradiction
  intro bad
  have z := all.get ⟨0,n⟩
  exact Nat.not_le.mpr low (count_obstruction w hs bad nd total z).2

/-- 直接接回假设的临界图，支撑中去掉中心。 -/
theorem critical_counts {support : List V} (h : Critical G support) (w : Wheel G v x) :
    ∃ l : List V, Supports (cut G v) l ∧ v ∉ l ∧
      ∃ all : List (State G v l), all.Nodup ∧ (∀ z, z ∈ all) ∧
        120 ∣ all.length ∧ 240 ≤ all.length := by
  obtain ⟨m,hs,absent,⟨z⟩,_⟩ := criticalWitness h w
  obtain ⟨all,nd,total⟩ := finite_states G v m
  exact ⟨m,hs,absent,all,nd,total,count_obstruction w hs
    (h.no_double w.rim (Nat.le_refl 5)) nd total z⟩

end Xinghan.Fixed
