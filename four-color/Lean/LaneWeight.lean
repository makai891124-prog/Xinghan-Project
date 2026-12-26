import LaneHall
import FiberSize

/-!
# 同一第一位分块的配对权重

若当前边界的 B、C 两色有相同的第一位，二者恰好占据这一位的全部色名。
给定每个顶点的第一位即可读出整片 BC 可用点集。因此同块所有状态共享
一条 BC 路。块的大小由不接触固定点的同位分量数决定。
-/

namespace Xinghan.Fixed

open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat)
open Xinghan.Shadow.Ink (B C)
open Xinghan.Kempe (Color)
open Xinghan.BitFiber (Cell ids)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {b : Seat → Color} {S : List (State G v l)}

def lanePin (x : Seat → V) (l : List V) (u : V) : Prop :=
  u ∉ l ∨ ∃ i, x i = u

theorem laneSupport (x : Seat → V) (l : List V) : ∀ u, ¬ lanePin x l u → u ∈ l :=
  fun _ free => Classical.byContradiction (fun h => free (.inl h))

noncomputable def maskRows (S : List (State G v l)) (z : State G v l) :=
  Sieve.restrictTo S (fun d => BitFiber.mask d.val = BitFiber.mask z.val)

theorem mem_maskRows {d z : State G v l} :
    d ∈ maskRows S z ↔ d ∈ S ∧ BitFiber.mask d.val = BitFiber.mask z.val :=
  lane_restrict

theorem maskRows_nd (nd : S.Nodup) (z : State G v l) : (maskRows S z).Nodup := nd.filter _

theorem maskRows_sub (S : List (State G v l)) (z : State G v l) : maskRows S z ⊆ S :=
  fun {_} h => (mem_maskRows.mp h).1

/-- 固定支撑外的默认色和五个边界点，恰好得到有名纤维里相同第一位的全部状态。 -/
theorem maskRows_cell (table : RimTable x b S) (z : State G v l) (hz : z ∈ S)
    (c : V → Color) :
    c ∈ (maskRows S z).map Subtype.val ↔ Cell (cut G v).edge (lanePin x l) z.val c := by
  have rim := (table.exact_mem z).mp hz
  constructor
  · intro h
    obtain ⟨d,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨inside,same⟩ := mem_maskRows.mp m
    refine ⟨d.property.1,?_,same⟩
    intro u fixed
    rcases fixed with off|⟨i,rfl⟩
    · exact (d.property.2 u off).trans (z.property.2 u off).symm
    · exact congrFun (((table.exact_mem _).mp inside).trans rim.symm) i
  · rintro ⟨hc,fixed,same⟩
    let d : State G v l :=
      ⟨c,hc,fun u off => (fixed u (.inl off)).trans (z.property.2 u off)⟩
    have eq : d.val ∘ x = z.val ∘ x := funext (fun i => fixed _ (.inr ⟨i,rfl⟩))
    exact List.mem_map.mpr ⟨d,mem_maskRows.mpr ⟨(table.exact_mem d).mpr (eq.trans rim),same⟩,rfl⟩

theorem maskRows_weight (table : RimTable x b S) (z : State G v l) (hz : z ∈ S) :
    (maskRows S z).length = 2 ^ (ids (laneSupport x l) (cut G v).edge z.val).length := by
  let support := laneSupport x l
  let block := BitFiber.block support (cut G v).edge z.val
  have same (c : V → Color) : c ∈ (maskRows S z).map Subtype.val ↔ c ∈ block :=
    (maskRows_cell table z hz c).trans (BitFiber.mem_block support z.property.1).symm
  have nd : ((maskRows S z).map Subtype.val).Nodup :=
    List.pairwise_map.mpr ((maskRows_nd table.nodup z).imp (fun ne eq => ne (Subtype.ext eq)))
  have uniq : block.Nodup := BitFiber.block_nd _ _ _
  have eq := Nat.le_antisymm (nd.length_le_of_subset (fun {c} m => (same c).mp m))
    (uniq.length_le_of_subset (fun {c} m => (same c).mpr m))
  rw [List.length_map] at eq
  exact eq.trans (BitFiber.block_length _ _ _)

theorem two_in_one_bit (a b t : Color) (ne : a ≠ b) (same : a.1 = b.1) (ht : t.1 = a.1) :
    t = a ∨ t = b := by
  by_cases eq : t.2 = a.2
  · exact .inl (Prod.ext ht eq)
  have diff : a.2 ≠ b.2 := fun h => ne (Prod.ext same h)
  have snd := (Bool.eq_not_of_ne eq).trans (Bool.eq_not_of_ne diff.symm).symm
  exact .inr (Prod.ext (ht.trans same) snd)

theorem maskRows_active (w : Wheel G v x) (bad : ¬ DoubleUse G v)
    (table : RimTable x b S) (z : State G v l) (hz : z ∈ S)
    (pair : (ink w z B).1 = (ink w z C).1) (d : State G v l) (hd : d ∈ maskRows S z) :
    active w d (lane w z) := by
  obtain ⟨m,same⟩ := mem_maskRows.mp hd
  have eq := ((table.exact_mem _).mp m).trans ((table.exact_mem _).mp hz).symm
  obtain ⟨start,names⟩ := (Return.same_chart_iff w bad d z).mp eq
  constructor
  · rw [start]
    exact old_route w bad z
  · intro u hu
    unfold lane
    rw [names]
    have ne : ink w z B ≠ ink w z C := fun h => by cases (actual w bad z).separate h
    apply two_in_one_bit _ _ _ ne pair
    have fixed : (d.val u).1 = (z.val u).1 := congrFun same u
    rw [fixed]
    exact hu.elim (fun h => congrArg Prod.fst h) (fun h => (congrArg Prod.fst h).trans pair.symm)

/-- 同位的 BC 使整块共享区域，故其二次幂权重至多占全部有名状态的一半。 -/
theorem lane_weight (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (table : RimTable x b S) (z : State G v l) (hz : z ∈ S)
    (pair : (ink w z B).1 = (ink w z C).1) :
    2 * 2 ^ (ids (laneSupport x l) (cut G v).edge z.val).length ≤ S.length := by
  rw [← maskRows_weight table z hz]
  have all := maskRows_active w bad table z hz pair
  exact lane_half w hs bad table (maskRows_nd table.nodup z) (maskRows_sub S z)
    (fun d hd e he => ⟨_,all d hd,all e he⟩)

theorem win_of_heavy_lane (w : Wheel G v x) (hs : Supports (cut G v) l)
    (table : RimTable x b S) (z : State G v l) (hz : z ∈ S)
    (pair : (ink w z B).1 = (ink w z C).1)
    (heavy : S.length < 2 * 2 ^ (ids (laneSupport x l) (cut G v).edge z.val).length) :
    DoubleUse G v :=
  Classical.byContradiction (fun bad => (Nat.not_le.mpr heavy) (lane_weight w hs bad table z hz pair))

theorem aligned_changes_mask (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (table : RimTable x b S) (z : State G v l) (hz : z ∈ S)
    (pair : (ink w z B).1 = (ink w z C).1) :
    BitFiber.mask (aligned w hs bad z).val ≠ BitFiber.mask z.val := by
  intro eq
  have inside := (table.exact_mem _).mpr ((aligned_rim w hs bad z).trans ((table.exact_mem z).mp hz))
  have all := maskRows_active w bad table z hz pair
  exact apart w hs bad z _ (all z (mem_maskRows.mpr ⟨hz,rfl⟩))
    (all _ (mem_maskRows.mpr ⟨inside,eq⟩))

/-- 若两张第一位读数已覆盖整个纤维，两块必须等重，且自由分量数相等。
    无须另假设两读数不同。 -/
theorem two_lane_weights (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (table : RimTable x b S) (z d : State G v l)
    (hz : z ∈ S) (hd : d ∈ S) (pair : (ink w z B).1 = (ink w z C).1)
    (cover : ∀ y ∈ S, BitFiber.mask y.val = BitFiber.mask z.val ∨
      BitFiber.mask y.val = BitFiber.mask d.val) :
    BitFiber.mask z.val ≠ BitFiber.mask d.val ∧
    2 * 2 ^ (ids (laneSupport x l) (cut G v).edge z.val).length = S.length ∧
    2 * 2 ^ (ids (laneSupport x l) (cut G v).edge d.val).length = S.length ∧
    (ids (laneSupport x l) (cut G v).edge z.val).length =
      (ids (laneSupport x l) (cut G v).edge d.val).length := by
  have diff : BitFiber.mask z.val ≠ BitFiber.mask d.val := by
    intro eq
    have inside := (table.exact_mem _).mpr ((aligned_rim w hs bad z).trans ((table.exact_mem z).mp hz))
    apply aligned_changes_mask w hs bad table z hz pair
    exact (cover _ inside).elim id (fun h => h.trans eq.symm)
  have rim := ((table.exact_mem _).mp hd).trans ((table.exact_mem _).mp hz).symm
  have names := ((Return.same_chart_iff w bad d z).mp rim).2
  have left := lane_weight w hs bad table z hz pair
  have right := lane_weight w hs bad table d hd (by rw [names]; exact pair)
  have incl : S ⊆ maskRows S z ++ maskRows S d := by
    intro y m
    exact List.mem_append.mpr ((cover y m).imp
      (fun h => mem_maskRows.mpr ⟨m,h⟩) (fun h => mem_maskRows.mpr ⟨m,h⟩))
  have total := table.nodup.length_le_of_subset incl
  rw [List.length_append,maskRows_weight table z hz,maskRows_weight table d hd] at total
  exact ⟨diff,by omega,by omega,(Nat.pow_right_inj (a := 2) (by decide)).mp (by omega)⟩

end Xinghan.Fixed
