import LaneWeight
import ThreeReadings

/-! # 两张 BC 读数之间的逐路变色

五步回返在全体同边界实现上为满射。若至多两张 BC 读数，
对任意指定的另一块实现，可以倒推到本块的一份前驱。
前驱和本块原实现沿每条旧 BC 路逐点同色，因而旧 C 的变化
适用于任意跨块配对，无须已知这两份实现彼此为五步后继。
-/

namespace Xinghan.Fixed

open Xinghan.Reduction (Graph Supports cut DoubleUse reverse_walk)
open Xinghan.Shadow (Seat)
open Xinghan.Shadow.Seat
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Two switchAt)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {b : Seat → Color} {S : List (State G v l)} {z d y : State G v l}
  {F : V → V → Prop} {i j : V}

def TwoMasks (S : List (State G v l)) (z d : State G v l) : Prop :=
  ∀ y ∈ S, BitFiber.mask y.val = BitFiber.mask z.val ∨ BitFiber.mask y.val = BitFiber.mask d.val

theorem twin_names (w : Wheel G v x) (bad : ¬ DoubleUse G v)
    (table : RimTable x b S) (hz : z ∈ S) (hd : d ∈ S) :
    root w z = root w d ∧ ink w z = ink w d :=
  (Return.same_chart_iff w bad z d).mp (((table.exact_mem _).mp hz).trans
    ((table.exact_mem _).mp hd).symm)

theorem twin_predecessor (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (table : RimTable x b S) (hz : z ∈ S) (hd : d ∈ S)
    (pair : (ink w z B).1 = (ink w z C).1) (two : TwoMasks S z d) :
    ∃ y ∈ S, BitFiber.mask y.val = BitFiber.mask z.val ∧ aligned w hs bad y = d := by
  obtain ⟨y,eq⟩ := aligned_onto w hs bad d
  have hy : y ∈ S := by
    have h := aligned_rim w hs bad y
    rw [eq] at h
    exact (table.exact_mem _).mpr (h.symm.trans ((table.exact_mem _).mp hd))
  have pair' : (ink w y B).1 = (ink w y C).1 := by
    rw [(twin_names w bad table hy hz).2]
    exact pair
  refine ⟨y,hy,(two _ hy).resolve_right (fun h => ?_),eq⟩
  apply aligned_changes_mask w hs bad table y hy pair'
  rw [eq,h]

/-- 在相同第一位下，从同色起点出发的一条 BC 路逐点同色。 -/
theorem anchored_bc (w : Wheel G v x) (bad : ¬ DoubleUse G v)
    (table : RimTable x b S) (hz : z ∈ S) (hy : y ∈ S)
    (pair : (ink w z B).1 = (ink w z C).1) (same : BitFiber.mask y.val = BitFiber.mask z.val)
    (sub : ∀ i j, F i j → (cut G v).edge i j)
    (atStart : z.val i = y.val i)
    (path : Link F z.val (ink w z B) (ink w z C) i j) :
    z.val j = y.val j ∧ Link F y.val (ink w z B) (ink w z C) i j := by
  have both : ∀ a, Two z.val (ink w z B) (ink w z C) a →
      Two y.val (ink w z B) (ink w z C) a := by
    have val := (maskRows_active w bad table z hz pair y (mem_maskRows.mpr ⟨hy,same⟩)).2
    unfold lane at val
    rwa [(twin_names w bad table hy hz).2] at val
  induction path with
  | start h => exact ⟨atStart,.start (both _ h)⟩
  | step prev e h ih =>
    have edge := Reduction.undirect (G := cut G v) (e.imp (sub _ _) (sub _ _))
    exact ⟨force_neighbor (z.property.1 _ _ edge) (y.property.1 _ _ edge) prev.ends h
      (both _ h) ih.1, ih.2.step e (both _ h)⟩

theorem twin_old_c (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (table : RimTable x b S) (hz : z ∈ S) (hd : d ∈ S)
    (pair : (ink w z B).1 = (ink w z C).1) (two : TwoMasks S z d)
    (sub : ∀ i j, F i j → (cut G v).edge i j)
    (path : Link F z.val (ink w z B) (ink w z C) (pos x (root w z) q) (pos x (root w z) s)) :
    ∃ u, u ∈ l ∧ ¬ G.edge v u ∧ z.val u = ink w z C ∧ d.val u ≠ z.val u ∧
      Link F z.val (ink w z B) (ink w z C) (pos x (root w z) s) u := by
  obtain ⟨y,hy,same,eq⟩ := twin_predecessor w hs bad table hz hd pair two
  obtain ⟨base,names⟩ := twin_names w bad table hy hz
  have start (a : Seat) : z.val (pos x (root w z) a) = y.val (pos x (root w z) a) :=
    congrFun (((table.exact_mem _).mp hz).trans ((table.exact_mem _).mp hy).symm) _
  have forward := (anchored_bc w bad table hz hy pair same sub (start q) path).2
  rw [← base,← names] at forward
  obtain ⟨u,mem,off,_,was,ne,trail⟩ := aligned_every w hs bad y sub forward
  rw [eq] at ne
  rw [names] at was
  rw [base,names] at trail
  have pair' : (ink w y B).1 = (ink w y C).1 := by rw [names]; exact pair
  have trail' := trail
  rw [← names] at trail'
  obtain ⟨id,back⟩ := anchored_bc w bad table hy hz pair' same.symm sub (start s).symm trail'
  rw [names] at back
  exact ⟨u,mem,off,id.symm.trans was,fun h => ne (h.trans id.symm),back⟩


/-- 同一双块表的任意跨块配对，均可用作两张读数的代表。 -/
theorem TwoMasks.rebase {a g : State G v l} (two : TwoMasks S a g)
    (hz : z ∈ S) (hd : d ∈ S) (ne : BitFiber.mask z.val ≠ BitFiber.mask d.val) :
    TwoMasks S z d := by
  intro y hy
  rcases two _ hz with e|e <;> rcases two _ hd with f|f
  · exact False.elim (ne (e.trans f.symm))
  · exact (two y hy).imp (fun h => h.trans e.symm) (fun h => h.trans f.symm)
  · exact (two y hy).symm.imp (fun h => h.trans e.symm) (fun h => h.trans f.symm)
  · exact False.elim (ne (e.trans f.symm))

theorem twin_change_c (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (table : RimTable x b S) (hz : z ∈ S) (hd : d ∈ S)
    (pair : (ink w z B).1 = (ink w z C).1) (two : TwoMasks S z d) :
    ∃ u, z.val u = ink w z C ∧ d.val u ≠ z.val u := by
  obtain ⟨u,_,_,ec,ne,_⟩ :=
    twin_old_c w hs bad table hz hd pair two (fun _ _ e => e) (old_route w bad z)
  exact ⟨u,ec,ne⟩

/-- 单次交换若能跨过两块，所用色对必须含 C。 -/
theorem twin_switch_c (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (table : RimTable x b S) (hz : z ∈ S) (hd : d ∈ S)
    (pair : (ink w z B).1 = (ink w z C).1) (two : TwoMasks S z d)
    {u : V} {a g : Color} (eq : d.val = switchAt (cut G v).edge z.val a g u) :
    ink w z C = a ∨ ink w z C = g := by
  obtain ⟨j,ec,ne⟩ := twin_change_c w hs bad table hz hd pair two
  have visit : Link (cut G v).edge z.val a g u j := by
    apply Classical.byContradiction
    intro no
    apply ne
    rw [eq,Kempe.switchAt,Kempe.paint_out no]
  rw [← ec]
  exact visit.ends

end Xinghan.Fixed
