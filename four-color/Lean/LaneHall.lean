import Fiber
import Reroute

/-!
# 整个有名边界类上的配对约束

在边界色名完全固定的状态表上，五步对齐给出一个单射，每一项都被送到
与自己没有共同可用 BC 区域的状态。这里允许不同状态对使用不同的共同
区域，且两张子表可重叠。所有长度都计着色状态，每份状态只计一次。
-/

namespace Xinghan.Fixed

open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat)
open Xinghan.Kempe (Color)
open Xinghan.Sieve (count restrictTo hit full)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {b : Seat → Color} {S A B : List (State G v l)}

structure RimTable (x : Seat → V) (b : Seat → Color) (S : List (State G v l)) : Prop where
  nodup : S.Nodup
  exact_mem : ∀ z, z ∈ S ↔ z.val ∘ x = b

theorem rim_table_exists (G : Graph V) (v : V) (l : List V) (x : Seat → V) (b : Seat → Color) :
    ∃ S : List (State G v l), RimTable x b S := by
  classical
  obtain ⟨xs,nd,all⟩ := finite_states G v l
  refine ⟨restrictTo xs (fun z => z.val ∘ x = b),nd.filter _,?_⟩
  intro z
  simp [restrictTo,all]

def SharesLane (w : Wheel G v x) (z d : State G v l) : Prop :=
  ∃ r, active w z r ∧ active w d r

/-- 在同一有名边界下，共用区域等价于双色点集交集中存在一条走法。 -/
theorem shares_lane_iff (w : Wheel G v x) (bad : ¬ DoubleUse G v) (z d : State G v l)
    (same : z.val ∘ x = d.val ∘ x) :
    SharesLane w z d ↔ Kempe.Walk (cut G v).edge (fun u => lane w z u ∧ lane w d u)
      (pos x (root w z) .q) (pos x (root w z) .s) := by
  constructor
  · rintro ⟨_,h,k⟩
    exact stay_inside h.1 (fun u path => ⟨h.2 u path.ends,k.2 u path.ends⟩)
  · intro path
    have eq := ((Return.same_chart_iff w bad z d).mp same).1
    exact ⟨_,⟨path,fun _ h => h.1⟩,⟨eq ▸ path,fun _ h => h.2⟩⟩

theorem aligned_misses (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    ¬ SharesLane w z (aligned w hs bad z) := by
  rintro ⟨r,h,k⟩
  exact apart w hs bad z r h k

theorem aligned_subset (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (table : RimTable x b S) (sub : A ⊆ S) :
    A.map (aligned w hs bad) ⊆ S := by
  intro d h
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp h
  exact (table.exact_mem _).mpr ((aligned_rim w hs bad z).trans ((table.exact_mem _).mp (sub m)))

theorem aligned_nodup (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (nd : A.Nodup) :
    (A.map (aligned w hs bad)).Nodup :=
  List.pairwise_map.mpr (nd.imp (fun ne eq => ne (aligned_inj w hs bad _ _ eq)))

theorem lane_restrict {P : State G v l → Prop} {z : State G v l} :
    z ∈ restrictTo S P ↔ z ∈ S ∧ P z := by
  simp [restrictTo]

/-- 把无共同区域的两状态视为可配对，任意子族的可配对邻集至少与该子族等大。 -/
theorem lane_neighbors (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (table : RimTable x b S) (nd : A.Nodup) (sub : A ⊆ S) :
    A.length ≤ count S (fun d => ∃ z ∈ A, ¬ SharesLane w z d) := by
  have incl : A.map (aligned w hs bad) ⊆
      restrictTo S (fun d => ∃ z ∈ A, ¬ SharesLane w z d) := by
    intro d m
    refine lane_restrict.mpr ⟨aligned_subset w hs bad table sub m,?_⟩
    obtain ⟨z,h,rfl⟩ := List.mem_map.mp m
    exact ⟨z,h,aligned_misses w hs bad z⟩
  simpa only [List.length_map,count] using (aligned_nodup w hs bad nd).length_le_of_subset incl

/-- 两张子表中每个跨表状态对各有一处共同可用区域，故第一表的像避开第二表。 -/
theorem lane_hall (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (table : RimTable x b S) (na : A.Nodup) (nb : B.Nodup)
    (sa : A ⊆ S) (sb : B ⊆ S) (cross : ∀ z ∈ A, ∀ d ∈ B, SharesLane w z d) :
    A.length + B.length ≤ S.length := by
  have nd : (A.map (aligned w hs bad) ++ B).Nodup := by
    refine List.nodup_append.mpr ⟨aligned_nodup w hs bad na,nb,?_⟩
    intro y hy d hd eq
    subst d
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact aligned_misses w hs bad z (cross z hz _ hd)
  have incl : A.map (aligned w hs bad) ++ B ⊆ S := by
    intro d m
    exact (List.mem_append.mp m).elim (fun h => aligned_subset w hs bad table sa h) (fun h => sb h)
  simpa only [List.length_append,List.length_map] using nd.length_le_of_subset incl

theorem lane_half (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (table : RimTable x b S) (na : A.Nodup) (sa : A ⊆ S)
    (cross : ∀ z ∈ A, ∀ d ∈ A, SharesLane w z d) :
    2 * A.length ≤ S.length := by
  rw [Nat.two_mul]
  exact lane_hall w hs bad table na na sa sa cross

/-- 对角线由旧路存在性自动给出，只须检验不同状态之间的共用性。 -/
theorem lane_half_distinct (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (table : RimTable x b S) (na : A.Nodup) (sa : A ⊆ S)
    (cross : ∀ z ∈ A, ∀ d ∈ A, z ≠ d → SharesLane w z d) :
    2 * A.length ≤ S.length := by
  apply lane_half w hs bad table na sa
  intro z m d n
  by_cases eq : z = d
  · subst d
    have h : active w z (lane w z) := ⟨old_route w bad z,fun _ t => t⟩
    exact ⟨_,h,h⟩
  · exact cross z m d n eq

/-! ## 区域并集的容斥计数 -/

def laneEvent (w : Wheel G v x) (r : V → Prop) (z : State G v l) : Prop :=
  active w z r

/-- 两侧各用一组区域筛选状态。用于见证交叠的区域也可在两组之外。 -/
def CrossLanes (w : Wheel G v x) (S : List (State G v l)) (R T : List (V → Prop)) : Prop :=
  ∀ z ∈ S, hit R (laneEvent w) z → ∀ d ∈ S, hit T (laneEvent w) d → SharesLane w z d

variable {R T : List (V → Prop)}

theorem lane_hall_count (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (table : RimTable x b S) (cross : CrossLanes w S R T) :
    count S (hit R (laneEvent w)) + count S (hit T (laneEvent w)) ≤ S.length := by
  unfold count
  refine lane_hall w hs bad table (table.nodup.filter _) (table.nodup.filter _)
    (fun {_} m => (lane_restrict.mp m).1) (fun {_} m => (lane_restrict.mp m).1) ?_
  intro z m d n
  obtain ⟨a,h⟩ := lane_restrict.mp m
  obtain ⟨e,k⟩ := lane_restrict.mp n
  exact cross z a h d e k

theorem lane_hall_sieve (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (table : RimTable x b S) (cross : CrossLanes w S R T) :
    full S R (laneEvent w) + full S T (laneEvent w) ≤ (S.length : Int) := by
  rw [← Sieve.inclusion_exclusion,← Sieve.inclusion_exclusion]
  exact_mod_cast lane_hall_count w hs bad table cross

theorem lane_half_sieve (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (table : RimTable x b S) (cross : CrossLanes w S R R) :
    2 * full S R (laneEvent w) ≤ (S.length : Int) := by
  have h := lane_hall_sieve w hs bad table cross
  omega

/-- 只用前两阶交叠计数即可排除超过配对容量的情形。 -/
theorem win_of_lane_hall (w : Wheel G v x) (hs : Supports (cut G v) l)
    (table : RimTable x b S) (cross : CrossLanes w S R T)
    (over : S.length + Sieve.second S R (laneEvent w) + Sieve.second S T (laneEvent w) <
      Sieve.first S R (laneEvent w) + Sieve.first S T (laneEvent w)) :
    DoubleUse G v := by
  apply Classical.byContradiction
  intro bad
  have h := lane_hall_count w hs bad table cross
  have hr := Sieve.bonferroni_two S R (laneEvent w)
  have ht := Sieve.bonferroni_two S T (laneEvent w)
  omega

end Xinghan.Fixed
