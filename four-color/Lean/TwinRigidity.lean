import EarlyRun
import CrossMask

/-!
# 跨块交换与五步全阻挡不能同时饱和

旧 B 的损失看出发点，旧 C 的损失看指定终点的前驱。
全篇只在实际通过五次联合阻挡测试的起点上使用回返规律。
-/

namespace Xinghan.Twin

open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Two switchAt)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport)
open Classical

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c d y : V → Color} {u : V}

noncomputable abbrev RimCell (G : Graph V) (v : V) (x : Seat → V) (l : List V) (c : V → Color) :=
  block (laneSupport x l) (cut G v).edge c

abbrev Split (G : Graph V) (v : V) (x : Seat → V) (l : List V) (c d : V → Color) :=
  BitFiber.TwoMasks (cut G v).edge (lanePin x l) c (mask c) (mask d)

theorem chart_of_same (ch : Chart (c ∘ x) p f) (same : Same (lanePin x l) c d) :
    Chart (d ∘ x) p f := by
  have e : d ∘ x = c ∘ x := funext fun i => same _ (.inr ⟨i,rfl⟩)
  rwa [e]

theorem old_b_neighbor (hc : Good G v c) (ch : Chart (c ∘ x) p f)
    (jam : Stuck5 G v x f c) :
    ∃ u, (cut G v).edge (x s) u ∧ c u = f B := by
  have path : Link (cut G v).edge c (c (x q)) (c (x s)) (x q) (x s) := (jam 0 (by decide)).1
  have neq : c (x q) ≠ c (x s) := by
    rw [show c (x q) = f B from ch.read q,show c (x s) = f C from ch.read s]
    exact fun eq => nomatch ch.separate eq
  have last {i j} (path : Link (cut G v).edge c (c i) (c j) i j) (ne : c i ≠ c j) :
      ∃ u, (cut G v).edge j u ∧ c u = c i := by
    cases path with
    | start => exact False.elim (ne rfl)
    | @step _ y prev edge _ =>
      have e := Reduction.undirect (G := cut G v) edge
      exact ⟨_,(cut G v).symm e,prev.ends.resolve_right (hc _ _ e)⟩
  obtain ⟨j,e,a⟩ := last path neq
  exact ⟨j,e,a.trans (ch.read q)⟩

theorem loses_neighbor (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (jam : Stuck5 G v x f c) (e : (cut G v).edge (x s) u) (old : c u = f B) :
    mask (back5 G v x f c l) u ≠ mask c u := by
  intro eq
  obtain ⟨good,same⟩ := Fixed.back5_valid w hs hc ch jam
  have bne : f B ≠ f C := fun eq => nomatch ch.separate eq
  have atS : back5 G v x f c l (x s) = f C := (same _ (.inr ⟨s,rfl⟩)).trans (ch.read s)
  have e' := Fixed.two_in_one_bit _ _ (back5 G v x f c l u) bne pair
    (eq.trans (congrArg Prod.fst old))
  rcases e' with hit|hit
  · exact Fixed.back5_old_b w hs hc ch jam e old (hit.trans old.symm)
  · exact good _ _ e (atS.trans hit.symm)

theorem lands_other (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (hd : Good G v d) (ch : Chart (c ∘ x) p f)
    (pair : (f B).1 = (f C).1) (sd : Same (lanePin x l) c d) (two : Split G v x l c d)
    (my : y ∈ RimCell G v x l c) (jam : Stuck5 G v x f y) :
    back5 G v x f y l ∈ RimCell G v x l d := by
  obtain ⟨hy,sy,ey⟩ := (mem_block (laneSupport x l) hc).mp my
  have chy := chart_of_same ch sy
  obtain ⟨pr,fix⟩ := Fixed.back5_valid w hs hy chy jam
  have sc : Same (lanePin x l) c (back5 G v x f y l) :=
    fun i h => (fix i h).trans (sy i h)
  refine (mem_block (laneSupport x l) hd).mpr
    ⟨pr,fun i h => (sc i h).trans (sd i h).symm,(two _ pr sc).resolve_left ?_⟩
  intro eq
  obtain ⟨i,e,a⟩ := old_b_neighbor hy chy jam
  exact loses_neighbor w hs hy chy pair jam e a (congrFun (eq.trans ey.symm) i)

theorem target_loses_c (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (my : y ∈ RimCell G v x l c) (jam : Stuck5 G v x f y)
    (eq : back5 G v x f y l = d) : ∃ i, c i = f C ∧ d i ≠ c i := by
  obtain ⟨hy,sy,ey⟩ := (mem_block (laneSupport x l) hc).mp my
  obtain ⟨i,old,lost,path⟩ := Fixed.back5_old_c w hs hy (chart_of_same ch sy) jam
  have incl (j) (h : Two y (f B) (f C) j) : Two c (f B) (f C) j := by
    apply Fixed.two_in_one_bit (f B) (f C) (c j) (fun h => nomatch ch.separate h) pair
    have e : mask c j = mask y j := congrFun ey.symm j
    exact e.trans (h.elim (fun t => congrArg Prod.fst t)
      (fun t => (congrArg Prod.fst t).trans pair.symm))
  have both := Fixed.stay_inside path (Q := fun j => Two y (f B) (f C) j ∧ Two c (f B) (f C) j)
    (fun j k => ⟨k.ends,incl j k.ends⟩)
  have agree := (Fixed.force_walk hy hc (sy _ (.inr ⟨s,rfl⟩)) both).1
  exact ⟨i,agree.symm.trans old,fun h => lost (by rw [eq,h,agree])⟩


theorem self_mem (hc : Good G v c) (x : Seat → V) (l : List V) : c ∈ RimCell G v x l c :=
  (mem_block (laneSupport x l) hc).mpr ⟨hc,fun _ _ => rfl,rfl⟩

theorem inject_on_list {I J : Type} {L : List I} (nd : L.Nodup) (g : I → J)
    (inj : ∀ a ∈ L, ∀ b ∈ L, g a = g b → a = b) : (L.map g).Nodup := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    have m : ∀ a ∈ L, a ∈ i :: L := fun a h => List.mem_cons_of_mem _ h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tail (fun a h b k => inj a (m _ h) b (m _ k))⟩
    intro bad
    obtain ⟨b,mem,eq⟩ := List.mem_map.mp bad
    exact off ((inj b (m _ mem) i (by simp) eq) ▸ mem)

theorem closed_onto {I : Type} {L R : List I} {g : I → I} (nd : L.Nodup)
    (size : R.length ≤ L.length) (into : ∀ a ∈ L, g a ∈ R)
    (inj : ∀ a ∈ L, ∀ b ∈ L, g a = g b → a = b) {z : I} (mem : z ∈ R) :
    ∃ y ∈ L, g y = z := by
  apply List.mem_map.mp
  apply byContradiction
  intro miss
  have n := List.nodup_cons.mpr ⟨miss,inject_on_list nd g inj⟩
  have sub : z :: L.map g ⊆ R := by
    intro d h
    rcases List.mem_cons.mp h with rfl|m
    · exact mem
    · obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
      exact into _ my
  have le := n.length_le_of_subset sub
  rw [List.length_cons,List.length_map] at le
  omega

/-- 起点所在块全阻挡时，指定的另一块实现必须改变起点的 B 和 C 两种旧颜色。 -/
theorem two_losses (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (hd : Good G v d) (ch : Chart (c ∘ x) p f)
    (pair : (f B).1 = (f C).1) (sd : Same (lanePin x l) c d)
    (two : Split G v x l c d) (size : (RimCell G v x l d).length ≤ (RimCell G v x l c).length)
    (jam : ∀ y ∈ RimCell G v x l c, Stuck5 G v x f y) :
    (∃ i, c i = f B ∧ d i ≠ c i) ∧ (∃ i, c i = f C ∧ d i ≠ c i) := by
  let g := fun y => back5 G v x f y l
  have into : ∀ a ∈ RimCell G v x l c, g a ∈ RimCell G v x l d :=
    fun a m => lands_other w hs hc hd ch pair sd two m (jam _ m)
  constructor
  · have m := self_mem hc x l
    have other := ((mem_block (laneSupport x l) hd).mp (into c m)).2.2
    obtain ⟨i,e,old⟩ := old_b_neighbor hc ch (jam _ m)
    refine ⟨i,old,fun h => loses_neighbor w hs hc ch pair (jam _ m) e old ?_⟩
    exact (congrFun other i).trans (congrArg Prod.fst h)
  · have inj : ∀ a ∈ RimCell G v x l c, ∀ b ∈ RimCell G v x l c, g a = g b → a = b := by
      intro a ha b hb
      obtain ⟨pa,sa,_⟩ := (mem_block (laneSupport x l) hc).mp ha
      obtain ⟨pb,sb,_⟩ := (mem_block (laneSupport x l) hc).mp hb
      exact Fixed.back5_inj w hs pa (chart_of_same ch sa) (jam a ha)
        pb (chart_of_same ch sb) (jam b hb)
    obtain ⟨y,my,eq⟩ := closed_onto (block_nd _ _ _) size into inj (self_mem hd x l)
    exact target_loses_c w hs hc ch pair my (jam _ my) eq

theorem must_use {E : V → V → Prop} {a g k : Color} (eq : d = switchAt E c a g u)
    (lost : ∃ i, c i = k ∧ d i ≠ c i) : k = a ∨ k = g := by
  obtain ⟨j,old,ne⟩ := lost
  have path : Link E c a g u j := by
    apply byContradiction
    intro off
    exact ne (by rw [eq,Kempe.switchAt,Kempe.paint_out off])
  rw [← old]
  exact path.ends

theorem cross_exit (w : Wheel G v x) (hs : Supports (cut G v) l)
    (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (two : Split G v x l c d) (size : (RimCell G v x l d).length ≤ (RimCell G v x l c).length)
    (step : Actual (cut G v).edge (lanePin x l) c d) (diff : mask c ≠ mask d) :
    ∃ y ∈ RimCell G v x l c, ¬ Stuck5 G v x f y := by
  apply byContradiction
  intro none
  have all : ∀ y ∈ RimCell G v x l c, Stuck5 G v x f y :=
    fun y h => byContradiction (fun no => none ⟨y,h,no⟩)
  obtain ⟨hc,hd,sd,_⟩ := step.common
  obtain ⟨lb,lc⟩ := two_losses w hs hc hd ch pair sd two size all
  obtain ⟨_,u,a,g,_,start,_,eq⟩ := step
  have neq : f B ≠ f C := fun h => nomatch ch.separate h
  have same : a.1 = g.1 := by
    rcases must_use eq lb with h|h <;> rcases must_use eq lc with k|k
    · exact (neq (h.trans k.symm)).elim
    · rwa [← h,← k]
    · rw [← k,← h]; exact pair.symm
    · exact (neq (h.trans k.symm)).elim
  apply diff
  rw [eq]
  exact (switch_projection_iff (cut G v).edge .fst start).mpr same


end Xinghan.Twin
