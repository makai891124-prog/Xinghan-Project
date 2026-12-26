import TwinRigidity
import TraceSieve

/-!
# 只看 BC 路的两端，直接检验指定起点

五步若全部受阻，q 的旧 C 邻点与 s 的旧 B 邻点必须同时离开 BC。
只剩两张第一位读数时，任何单步跨块都必须改动这两种颜色，矛盾。
不需要等重，不需要预设全体实现组成一个换色连通类。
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

variable {m n : V → Bool}

theorem old_c_neighbor (hc : Good G v c) (ch : Chart (c ∘ x) p f)
    (jam : Stuck5 G v x f c) :
    ∃ u, (cut G v).edge (x q) u ∧ c u = f C := by
  have path : Link (cut G v).edge c (c (x q)) (c (x s)) (x q) (x s) := (jam 0 (by decide)).1
  have neq : c (x q) ≠ c (x s) := by
    rw [show c (x q) = f B from ch.read q,show c (x s) = f C from ch.read s]
    exact fun eq => nomatch ch.separate eq
  have last {i j} (path : Link (cut G v).edge c (c i) (c j) j i) (ne : c i ≠ c j) :
      ∃ u, (cut G v).edge i u ∧ c u = c j := by
    cases path with
    | start => exact False.elim (ne rfl)
    | step prev edge _ =>
      have e := Reduction.undirect (G := cut G v) edge
      exact ⟨_,(cut G v).symm e,prev.ends.resolve_left (hc _ _ e)⟩
  obtain ⟨j,e,a⟩ := last (Reduction.reverse_walk path) neq
  exact ⟨j,e,a.trans (ch.read s)⟩

theorem loses_q_neighbor (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (jam : Stuck5 G v x f c) (e : (cut G v).edge (x q) u) (old : c u = f C) :
    mask (back5 G v x f c l) u ≠ mask c u := by
  intro eq
  obtain ⟨good,same⟩ := Fixed.back5_valid w hs hc ch jam
  have bne : f B ≠ f C := fun h => nomatch ch.separate h
  have atQ : back5 G v x f c l (x q) = f B := (same _ (.inr ⟨q,rfl⟩)).trans (ch.read q)
  have e' := Fixed.two_in_one_bit _ _ (back5 G v x f c l u) bne pair
    (eq.trans ((congrArg Prod.fst old).trans pair.symm))
  rcases e' with hit|hit
  · exact good _ _ e (atQ.trans hit.symm)
  · exact Fixed.back5_q_c w hs hc ch jam e old (hit.trans old.symm)

/-- 两个端点各有一个真实的邻点同时改变第一位。 -/
theorem endpoint_loss (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (jam : Stuck5 G v x f c) :
    (∃ i, c i = f B ∧ mask (back5 G v x f c l) i ≠ mask c i) ∧
    (∃ i, c i = f C ∧ mask (back5 G v x f c l) i ≠ mask c i) := by
  obtain ⟨i,e,a⟩ := old_b_neighbor hc ch jam
  obtain ⟨j,h,b⟩ := old_c_neighbor hc ch jam
  exact ⟨⟨i,a,loses_neighbor w hs hc ch pair jam e a⟩,
    ⟨j,b,loses_q_neighbor w hs hc ch pair jam h b⟩⟩

/-- 单次换色若把第一位改了，实际回返的第一位就必定是一张第三读数。 -/
theorem third_mask (w : Wheel G v x) (hs : Supports (cut G v) l)
    (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (step : Actual (cut G v).edge (lanePin x l) c d) (diff : mask c ≠ mask d)
    (jam : Stuck5 G v x f c) :
    let a := back5 G v x f c l
    Good G v a ∧ Same (lanePin x l) c a ∧ mask a ≠ mask c ∧ mask a ≠ mask d := by
  obtain ⟨hc,u,a,g,_,start,_,eq⟩ := step
  obtain ⟨ok,fix⟩ := Fixed.back5_valid w hs hc ch jam
  obtain ⟨⟨i,oldB,mB⟩,⟨j,oldC,mC⟩⟩ := endpoint_loss w hs hc ch pair jam
  refine ⟨ok,fix,fun e => mB (congrFun e i),?_⟩
  intro same
  have bi : d i ≠ c i := fun e => mB ((congrFun same i).trans (congrArg Prod.fst e))
  have cj : d j ≠ c j := fun e => mC ((congrFun same j).trans (congrArg Prod.fst e))
  have neq : f B ≠ f C := fun h => nomatch ch.separate h
  have aeq : a.1 = g.1 := by
    rcases must_use eq ⟨i,oldB,bi⟩ with h|h <;> rcases must_use eq ⟨j,oldC,cj⟩ with k|k
    · exact (neq (h.trans k.symm)).elim
    · rw [← h,← k]; exact pair
    · rw [← k,← h]; exact pair.symm
    · exact (neq (h.trans k.symm)).elim
  apply diff
  rw [eq]
  exact (switch_projection_iff (cut G v).edge .fst start).mpr aeq

theorem endpoint_clear (w : Wheel G v x) (hs : Supports (cut G v) l)
    (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (two : BitFiber.TwoMasks (cut G v).edge (lanePin x l) c m n)
    (step : Actual (cut G v).edge (lanePin x l) c d) (diff : mask c ≠ mask d) :
    ¬ Stuck5 G v x f c := by
  intro jam
  obtain ⟨pr,fix,ne,ne'⟩ := third_mask w hs ch pair step diff jam
  obtain ⟨hc,hd,sd,_⟩ := step.common
  rcases two c hc (fun _ _ => rfl) with h|h <;> rcases two d hd sd with k|k
  · exact diff (h.trans k.symm)
  · exact (two _ pr fix).elim (fun e => ne (e.trans h.symm)) (fun e => ne' (e.trans k.symm))
  · exact (two _ pr fix).elim (fun e => ne' (e.trans k.symm)) (fun e => ne (e.trans h.symm))
  · exact diff (h.trans k.symm)

theorem endpoint_wins (w : Wheel G v x) (hs : Supports (cut G v) l)
    (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (two : BitFiber.TwoMasks (cut G v).edge (lanePin x l) c m n)
    (step : Actual (cut G v).edge (lanePin x l) c d) (diff : mask c ≠ mask d) :
    (∃ i, FirstExit G v x f c i) ∧ DoubleUse G v := by
  obtain ⟨i,stop⟩ := first_exit (endpoint_clear w hs ch pair two step diff)
  exact ⟨⟨i,stop⟩,first_wins w step.1 ch stop⟩

end Xinghan.Twin
