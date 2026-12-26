import Cuts
import Fixed

/-!
# 合并旧双色路的两端，内部必然出现什么

固定底图。第一步仅用一条旧双色路。沿路的旧边差只有一种；
若另一份合法着色把两端合并，它在这条路上必须用齐三种非零边差。
对任意仍保留这条连接的子关系 F 都成立，故 F 可以只取所选路径的边。
-/
namespace Xinghan.Interior

open Xinghan.Reduction (Graph cut)
open Xinghan.Boundary (Color Proper)
open Xinghan.Kempe (Link Two)
open Xinghan.Cuts (Axis side fine diff label Six)
open Xinghan.Shadow (Seat Ink Chart atSeat next Merge)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Fixed (Good Wheel pos)

variable {V : Type} {E F : V → V → Prop} {c d : V → Color}
  {a b : Color} {u y z : V} {G : Graph V} {v : V}
  {x : Seat → V} {o : Seat} {f : Ink → Color}

/-- 只取从指定起点可达的那个双色分量中的实际边。 -/
def Along (F : V → V → Prop) (c : V → Color) (a b : Color) (u y z : V) : Prop :=
  F y z ∧ Link F c a b u y ∧ Link F c a b u z

theorem same_side {i : Axis} (ab : side i a = side i b) (h : Two c a b y) :
    side i (c y) = side i a := by
  rcases h with hy | hy
  · rw [hy]
  · rw [hy,ab]

/-- 若一个布尔读数在整个双色分量的每条边上翻转，它与旧组内位的异或恒定。 -/
theorem alternate (hc : Proper F c) {i : Axis} (ab : side i a = side i b)
    (g : V → Bool)
    (flips : ∀ y z, Along F c a b u y z → g y ≠ g z)
    (path : Link F c a b u y) :
    (fine i (c u) ^^ g u) = (fine i (c y) ^^ g y) := by
  induction path with
  | start => rfl
  | @step y z prev edge hz ih =>
    have now := prev.step edge hz
    have fg : g y ≠ g z :=
      edge.elim (fun e => flips _ _ ⟨e,prev,now⟩)
        (fun e => Ne.symm (flips _ _ ⟨e,now,prev⟩))
    have s := (same_side ab prev.ends).trans (same_side ab hz).symm
    exact ih.trans (Cuts.both_differ
      (fun eq => Cuts.proper_adj hc edge (Cuts.two_bits i s eq)) fg)

/-- 端点旧色不同而新色相同，故任一新分组都必须在某条边上不翻转。 -/
theorem every_label (hc : Proper F c) (hd : Proper F d)
    {i : Axis} (ab : side i a = side i b) (path : Link F c a b u y)
    (old : c u ≠ c y) (merged : d u = d y) (j : Axis) :
    ∃ z w, Along F c a b u z w ∧ diff (c z) (c w) = label i ∧
      diff (d z) (d w) = label j := by
  apply Classical.byContradiction
  intro none
  have flips (z w : V) (e : Along F c a b u z w) : side j (d z) ≠ side j (d w) := by
    intro eq
    have co := (same_side ab e.2.1.ends).trans (same_side ab e.2.2.ends).symm
    exact none ⟨z,w,e,(Cuts.same_iff_label i (hc z w e.1)).mp co,
      (Cuts.same_iff_label j (hd z w e.1)).mp eq⟩
  have eq := alternate hc ab (fun z => side j (d z)) flips path
  rw [merged] at eq
  have su := (same_side ab path.begins).trans (same_side ab path.ends).symm
  exact old (Cuts.two_bits i su (Bool.xor_left_inj.mp eq))

/-- 五个单重合并的旧见证。六对路只对所取的五份着色各自要求。 -/
def Phases (G : Graph V) (v : V) (x : Seat → V) : Prop :=
  ∀ o : Seat, ∃ c f, Good G v c ∧ Chart (c ∘ x) o f ∧ Six (cut G v).edge (G.edge v) c

theorem at_rim (w : Wheel G v x) (o : Seat) (e : G.edge v y) :
    ∃ j, y = pos x o j := by
  have m := ((w.view o).rim.2 y).mpr e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with h | h | h | h | h
  · exact ⟨p,h⟩
  · exact ⟨q,h⟩
  · exact ⟨r,h⟩
  · exact ⟨s,h⟩
  · exact ⟨t,h⟩

/-- 旧 B 和 C 在边界各有唯一一个位置。 -/
theorem singles (w : Wheel G v x) (h : Chart (c ∘ x) o f) (e : G.edge v y) :
    (c y = f B → y = pos x o q) ∧ (c y = f C → y = pos x o s) := by
  obtain ⟨j,rfl⟩ := at_rim w o e
  have name : c (pos x o j) = f (Shadow.raw j) := h.read j
  constructor
  · intro eq
    have key := h.separate (name.symm.trans eq)
    cases j <;> first | rfl | cases key
  · intro eq
    have key := h.separate (name.symm.trans eq)
    cases j <;> first | rfl | cases key

theorem route (w : Wheel G v x) (h : Chart (c ∘ x) o f)
    (six : Six (cut G v).edge (G.edge v) c) :
    Link (cut G v).edge c (f B) (f C) (pos x o q) (pos x o s) := by
  have ne : f B ≠ f C := fun e => nomatch h.separate e
  obtain ⟨u,y,hu,hy,eu,ey,path⟩ := six _ _ ne
  rwa [(singles w h hu).1 eu,(singles w h hy).2 ey] at path

/-- 该分量中任何一条边都至少有一端在中心的邻域之外。
    否则两端在新着色中只能用合并后的同一种颜色。 -/
theorem outside (w : Wheel G v x) (h : Chart (c ∘ x) o f) (hd : Good G v d)
    (merge : d (pos x o q) = d (pos x o s)) (sub : ∀ y z, F y z → (cut G v).edge y z)
    (e : Along F c (f B) (f C) u y z) :
    ¬ (G.edge v y ∧ G.edge v z) := by
  have one (a : V) (ha : G.edge v a) (two : Two c (f B) (f C) a) :
      d a = d (pos x o s) := by
    rcases two with h1 | h2
    · rw [(singles w h ha).1 h1,merge]
    · rw [(singles w h ha).2 h2]
  rintro ⟨ny,nz⟩
  exact hd _ _ (sub _ _ e.1) ((one y ny e.2.1.ends).trans (one z nz e.2.2.ends).symm)

/-- 对同一份旧图着色和固定的起终点，每一条保留此连接的子图都要用齐
    三种新边差。结论同时标出真实边、它的旧边差以及不全在圈上的事实。 -/
structure Spread (G : Graph V) (v : V) (c d : V → Color)
    (a b : Color) (u y : V) (i : Axis) : Prop where
  group : side i a = side i b
  linked : Link (cut G v).edge c a b u y
  every : ∀ (F : V → V → Prop), (∀ z w, F z w → (cut G v).edge z w) →
    Link F c a b u y → ∀ j : Axis, ∃ z w,
      Along F c a b u z w ∧ (cut G v).edge z w ∧ ¬ (G.edge v z ∧ G.edge v w) ∧
      diff (c z) (c w) = label i ∧ diff (d z) (d w) = label j

/-- 特别地，任意新分组都会切开某条原本同组的边。 -/
theorem Spread.split {i : Axis} (h : Spread G v c d a b u y i)
    (hc : Good G v c) (hd : Good G v d)
    (sub : ∀ z w, F z w → (cut G v).edge z w)
    (path : Link F c a b u y) (j : Axis) :
    ∃ z w, Along F c a b u z w ∧ (cut G v).edge z w ∧ ¬ (G.edge v z ∧ G.edge v w) ∧
      side i (c z) = side i (c w) ∧ side j (d z) ≠ side j (d w) := by
  have another : ∃ k : Axis, k ≠ j := by
    cases j
    · exact ⟨.second,fun h => nomatch h⟩
    · exact ⟨.parity,fun h => nomatch h⟩
    · exact ⟨.first,fun h => nomatch h⟩
  obtain ⟨k,ne⟩ := another
  obtain ⟨z,w,used,e,off,co,cn⟩ := h.every F sub path k
  refine ⟨z,w,used,e,off,(Cuts.same_iff_label i (hc z w e)).mpr co,?_⟩
  intro eq
  obtain ⟨_,_,unique⟩ := Cuts.edge_axis (hd z w e)
  exact ne ((unique k ((Cuts.same_iff_label k (hd z w e)).mpr cn)).trans (unique j eq).symm)

theorem spread_from_phase (w : Wheel G v x) (hc : Good G v c) (hd : Good G v d)
    (h : Chart (c ∘ x) o f) (six : Six (cut G v).edge (G.edge v) c)
    (merge : d (pos x o q) = d (pos x o s)) :
    ∃ i, Spread G v c d (f B) (f C) (pos x o q) (pos x o s) i := by
  have ne : f B ≠ f C := fun e => nomatch h.separate e
  have old : c (pos x o q) ≠ c (pos x o s) :=
    fun e => ne (((h.read q).symm.trans e).trans (h.read s))
  obtain ⟨i,group,_⟩ := Cuts.edge_axis ne
  refine ⟨i,group,route w h six,?_⟩
  intro F sub path j
  have hco : Proper F c := fun l r e => hc l r (sub _ _ e)
  have hdn : Proper F d := fun l r e => hd l r (sub _ _ e)
  obtain ⟨z,l,used,co,cn⟩ := every_label hco hdn group path old merge j
  exact ⟨z,l,used,sub z l used.1,outside w h hd merge sub used,co,cn⟩

def previous (i : Seat) := atSeat i t

theorem previous_q (x : Seat → V) (i : Seat) : pos x (previous i) q = x i :=
  congrArg x (Shadow.cycle i)

theorem previous_s (x : Seat → V) (i : Seat) :
    pos x (previous i) s = x (next (next i)) :=
  congrArg (fun z => x (next (next z))) (Shadow.cycle i)

/-- 任意新着色只要在第 i 条对角线上复用，就要在前一相位的旧 BC 路上
    产生全部三种新边差。并不需要假设它已经能补中心。 -/
theorem merged_diagonal (w : Wheel G v x) (phases : Phases G v x)
    (hd : Good G v d) {i : Seat} (merge : Merge (d ∘ x) i) :
    ∃ c f k, Good G v c ∧ Chart (c ∘ x) (previous i) f ∧ Six (cut G v).edge (G.edge v) c ∧
      Spread G v c d (f B) (f C) (x i) (x (next (next i))) k := by
  obtain ⟨c,f,hc,h,six⟩ := phases (previous i)
  have eq : d (pos x (previous i) q) = d (pos x (previous i) s) := by
    rw [previous_q,previous_s]
    exact merge
  obtain ⟨k,spread⟩ := spread_from_phase w hc hd h six eq
  rw [previous_q,previous_s] at spread
  exact ⟨c,f,k,hc,h,six,spread⟩

end Xinghan.Interior
