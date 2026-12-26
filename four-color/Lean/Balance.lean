import Orbit
import Names

/-!
# 同图计数与局部试验

在同一张删点图上计数。五个重复位置与二十四种全局色名分两步处理。
不用生成着色表。进一步允许只在一个换位不改变的观测条件下比较相邻两个色词。
-/

namespace Xinghan.Fixed

open Xinghan.Reduction
open Xinghan.Shadow (Seat Ink Chart tau)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.OrbitCount (fiber mem_fiber)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {o : Seat} {f : Ink → Color} {c : V → Color}

theorem root_iff (w : Wheel G v x) (bad : ¬ DoubleUse G v) (z : State G v l) :
    phase w z = 0 ↔ z.val (x p) = z.val (x r) := by
  unfold phase
  rw [index_zero,eq_comm]
  exact ((actual w bad z).unique p).symm

noncomputable def relabel (hs : Supports (cut G v) l)
    (z : State G v l) (a b : Color) : State G v l := by
  refine ⟨Names.change l a b z.val,?_,?_⟩
  · intro i j e h
    obtain ⟨hi,hj⟩ := hs.2 i j e
    rw [Names.change_at hi,Names.change_at hj] at h
    exact z.property.1 i j e (by simpa only [Kempe.flip_flip] using congrArg (Kempe.flip a b) h)
  · intro i hi
    rw [Names.change_off hi]
    exact z.property.2 i hi

theorem names_in_phase (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) {all : List (State G v l)}
    (nd : all.Nodup) (total : ∀ z, z ∈ all) :
    24 ∣ (fiber (phase w) all 0).length := by
  have no : ¬ Boundary.Colorable G.edge := fun ok => bad ((double_iff w.rim rfl).mpr ok)
  apply Names.names_dvd (w := x t) (fun z : State G v l => z.val)
    (nd.filter _) (fun _ _ h => Subtype.ext h)
    (in_table w hs p) (in_table w hs q) (in_table w hs s)
  · intro z hz
    exact four_positions no w.rim z.property.1 ((root_iff w bad z).mp (mem_fiber.mp hz).2)
  · intro z hz a b
    refine ⟨relabel hs z a b,mem_fiber.mpr ⟨total _,(root_iff w bad _).mpr ?_⟩,rfl⟩
    change Names.change l a b z.val (x p) = Names.change l a b z.val (x r)
    rw [Names.change_at (in_table w hs p), Names.change_at (in_table w hs r),
      (root_iff w bad z).mp (mem_fiber.mp hz).2]

/-- 若无共同见证，删点图的有名四色着色总数为 120 的倍数。 -/
theorem divisible (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) {all : List (State G v l)}
    (nd : all.Nodup) (total : ∀ z, z ∈ all) : 120 ∣ all.length := by
  obtain ⟨m,hm⟩ := names_in_phase w hs bad nd total
  exact ⟨m,by rw [count_diagonals w hs bad nd total,hm,← Nat.mul_assoc]⟩

theorem win_of_count (w : Wheel G v x) (hs : Supports (cut G v) l)
    {all : List (State G v l)} (nd : all.Nodup) (total : ∀ z, z ∈ all)
    (surprise : ¬ 120 ∣ all.length) : DoubleUse G v := by
  exact Classical.byContradiction fun bad => surprise (divisible w hs bad nd total)

/-- 固定一个边界色词和一个额外的内部观测条件，只比较其全图实现。 -/
noncomputable def group (all : List (State G v l)) (x : Seat → V) (o : Seat)
    (f : Ink → Color) (test : (V → Color) → Prop) := by
  classical
  exact all.filter fun z => decide (Chart (z.val ∘ x) o f ∧ test z.val)

theorem mem_group {all : List (State G v l)} {z : State G v l} {test : (V → Color) → Prop} :
    z ∈ group all x o f test ↔ z ∈ all ∧ Chart (z.val ∘ x) o f ∧ test z.val := by
  classical
  simp [group]

/-- 反向看，换位前用于起步的 p 是换位后局部的 r。
    要回到旧词，须新 r 与 t 在新 A、D 子图中断开。 -/
theorem reverse_chart (w : Wheel G v x) (bad : ¬ DoubleUse G v)
    (hc : Good G v c) (h : Chart (c ∘ x) (jump o) (f ∘ tau)) :
    Chart (move G v x o f c ∘ x) o f := by
  let y := pos x (jump o)
  have u := w.view (jump o)
  have no : ¬ Boundary.Colorable G.edge := fun ok => bad ((double_iff u.rim rfl).mpr ok)
  have seen (i) : c (y i) = f (tau (Shadow.raw i)) := h.read i
  have eq : c (y p) = c (y r) := (seen p).trans (seen r).symm
  have jam := (colorable_or_hub w.planar u.rim (u.ring p) (u.ring q) (u.ring r)
    (u.ring s) (u.ring t) hc eq).resolve_left no
  have nd : [y p,y q,y r,y s,y t].Nodup := u.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨_,pr,ps,_⟩,⟨_,qs,qt⟩,⟨_,rt⟩,_⟩ := nd
  have nc := five_noncrossing_both w.planar (u.spoke p) (u.spoke q) (u.spoke r)
    (u.spoke s) (u.spoke t) (u.ring p) (u.ring q) (u.ring r) (u.ring s) (u.ring t)
    pr ps qs qt rt
  have stop := (Kempe.five_side_breaks jam.1 eq.symm nc.1 nc.2 jam.2.1 jam.2.2.1).2
  have back (i) : c (pos x o i) =
      f (match i with | p => C | q => B | r => A | s => C | t => D) := by
    have e (j : Seat) : y j = pos x o (Shadow.atSeat s j) :=
      congrArg x (Shadow.reindex o s j)
    cases i
    · simpa only [e,Shadow.atSeat,Shadow.next,Shadow.raw,tau] using seen r
    · simpa only [e,Shadow.atSeat,Shadow.next,Shadow.raw,tau] using seen s
    · simpa only [e,Shadow.atSeat,Shadow.next,Shadow.raw,tau] using seen t
    · simpa only [e,Shadow.atSeat,Shadow.next,Shadow.raw,tau] using seen p
    · simpa only [e,Shadow.atSeat,Shadow.next,Shadow.raw,tau] using seen q
  have ndiff {a b : Ink} (he : f a = f b) : a = b := by
    have eq := h.separate (x := Shadow.rev a) (y := Shadow.rev b)
    simp only [Function.comp_apply, Shadow.tau_rev] at eq
    exact Shadow.rev_inj (eq he)
  have xr : y r = pos x o p := congrArg x (Shadow.reindex o s r)
  have xt : y t = pos x o r := congrArg x (Shadow.reindex o s t)
  have np : ¬ Block G v x o f c (pos x o r) := by
    intro link
    apply stop
    change Kempe.Link _ c (c (y p)) (c (y t)) (y r) (y t)
    rw [seen p, seen t,xr,xt]
    have sw : Kempe.Two c (f C) (f A) = Kempe.Two c (f A) (f C) :=
      funext fun _ => propext Or.comm
    change Kempe.Walk _ (Kempe.Two c (f C) (f A)) _ _
    rw [sw]
    exact link
  have ns : ¬ Block G v x o f c (pos x o s) :=
    fun h => np (h.step (.inr ((w.view o).edge r)) (.inl (back r)))
  have nq : ¬ Block G v x o f c (pos x o q) := by
    intro h
    have e := h.ends
    unfold Kempe.Two at e
    rw [back q] at e
    rcases e with e|e <;> cases ndiff e
  have nt : ¬ Block G v x o f c (pos x o t) := by
    intro h
    have e := h.ends
    unfold Kempe.Two at e
    rw [back t] at e
    rcases e with e|e <;> cases ndiff e
  refine ⟨fun {_ _} he => ndiff he,?_⟩
  intro i
  change Kempe.paint c (f A) (f C) (Block G v x o f c) (pos x o i) = _
  have hp : Block G v x o f c (pos x o p) := Kempe.Walk.start (Or.inr (back p))
  cases i
  · rw [Kempe.paint_in hp,back p]; exact Kempe.flip_right _ _
  · rw [Kempe.paint_out nq]; exact back q
  · rw [Kempe.paint_out np]; exact back r
  · rw [Kempe.paint_out ns]; exact back s
  · rw [Kempe.paint_out nt]; exact back t

/-- 不是只要求总数相同。任何不受这一次换位影响的试验都可作为额外的筛选条件。 -/
theorem test_balance (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) {all : List (State G v l)}
    (nd : all.Nodup) (total : ∀ z, z ∈ all)
    (test : (V → Color) → Prop)
    (stable : ∀ c, test c → test (move G v x o f c)) :
    (group all x o f test).length = (group all x (jump o) (f ∘ tau) test).length := by
  have inj : ∀ a b, onGraph w hs o f a = onGraph w hs o f b → a = b := by
    intro a b he
    simpa only [onGraph_twice] using congrArg (onGraph w hs o f) he
  apply Nat.le_antisymm
  · apply OrbitCount.size_le (nd.filter _) _ inj
    intro z hz
    obtain ⟨_,h,ok⟩ := mem_group.mp hz
    exact mem_group.mpr ⟨total _,move_chart w h (fun h' => bad (collision_wins w z.property.1 h h')),
      stable z.val ok⟩
  · apply OrbitCount.size_le (nd.filter _) _ inj
    intro z hz
    obtain ⟨_,h,ok⟩ := mem_group.mp hz
    exact mem_group.mpr ⟨total _,reverse_chart w bad z.property.1 h,stable z.val ok⟩

/-- 可以观测整个 AC 分组以及每个组外点的实色。 -/
def mask (a b : Color) (c : V → Color) (u : V) : Option Color :=
  if c u = a ∨ c u = b then none else some (c u)

theorem mask_preserved (G : Graph V) (v : V) (x : Seat → V) (o : Seat)
    (f : Ink → Color) (c : V → Color) :
    mask (f A) (f C) (move G v x o f c) = mask (f A) (f C) c := by
  funext u
  have ha : Kempe.Two (move G v x o f c) (f A) (f C) u ↔ Kempe.Two c (f A) (f C) u :=
    Kempe.two_paint_iff _ _ _ _ _
  unfold mask
  by_cases h : Kempe.Two c (f A) (f C) u
  · have hm := ha.mpr h
    unfold Kempe.Two at hm h
    simp only [hm,h,↓reduceIte]
  · have skip : ¬ Block G v x o f c u := fun link => h link.ends
    have same : move G v x o f c u = c u := Kempe.paint_out skip
    rw [same]

theorem win_of_mask (w : Wheel G v x) (hs : Supports (cut G v) l)
    {all : List (State G v l)} (nd : all.Nodup) (total : ∀ z, z ∈ all)
    (o : Seat) (f : Ink → Color) (record : V → Option Color)
    (ne : (group all x o f (fun c => mask (f A) (f C) c = record)).length ≠
      (group all x (jump o) (f ∘ tau) (fun c => mask (f A) (f C) c = record)).length) :
    DoubleUse G v := by
  apply Classical.byContradiction
  intro bad
  exact ne (test_balance w hs bad nd total _ (fun c hc => (mask_preserved G v x o f c).trans hc))

end Xinghan.Fixed
