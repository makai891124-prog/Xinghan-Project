import PullStep
import EarlyRun
import FiberSpectrum

/-!
# 五个时刻的阻挡都是同一份起点的事件

沿实际分量交换取逆像。中途若读数已经偏离预期，前面必有一次测试通过。
构造见证表时无需查询哪些着色成功，或预设五步一定闭合。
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

open Xinghan.Fixed (run5 turn paletteAt pos)

noncomputable def rewind (G : Graph V) (v : V) (x : Seat → V) (l : List V)
    (f : Ink → Color) : Nat → List (Box V) → List (Box V)
  | 0,L => L
  | i+1,L => rewind G v x l f i (pull (cut G v).edge l (paletteAt f i A) (paletteAt f i C)
      (pos x (turn i) p) L)

theorem rewind_iff (hs : Supports (cut G v) l) (x : Seat → V) (f : Ink → Color)
    (c : V → Color) (i : Nat) (L : List (Box V)) :
    Sieve.hit (rewind G v x l f i L) Fits c ↔ Sieve.hit L Fits (run5 G v x f c i) := by
  induction i generalizing L with
  | zero => rfl
  | succ i ih => rw [rewind,ih,pull_iff hs.2]; rfl

noncomputable def through (G : Graph V) (v : V) (x : Seat → V) (l : List V)
    (f : Ink → Color) : Nat → List (Box V)
  | 0 => [fun _ _ => True]
  | i+1 => both (through G v x l f i) (rewind G v x l f i (now (cut G v).edge l (pos x (turn i))))

def blockedAt (G : Graph V) (v : V) (x : Seat → V) (f : Ink → Color)
    (c : V → Color) (i : Nat) :=
  Jam (cut G v).edge (pos x (turn i)) (run5 G v x f c i) (run5 G v x f c i)

theorem through_iff (hs : Supports (cut G v) l) (x : Seat → V) (f : Ink → Color)
    (c : V → Color) (n : Nat) :
    Sieve.hit (through G v x l f n) Fits c ↔ ∀ i, i < n → blockedAt G v x f c i := by
  induction n with
  | zero => simp [through,Sieve.hit,Fits]
  | succ i ih =>
    rw [through,meet_iff,ih,rewind_iff hs,now_iff hs.2]
    exact ⟨fun ⟨h,k⟩ j m => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ m)).elim
      (h j) (fun e => e.symm ▸ k),fun h =>
        ⟨fun j m => h _ (Nat.lt_succ_of_lt m),h _ (Nat.lt_succ_self _)⟩⟩

noncomputable def traceTests (G : Graph V) (v : V) (x : Seat → V) (l : List V)
    (f : Ink → Color) (c : V → Color) :=
  compile (cut G v).edge (lanePin x l) c (through G v x l f 5)

theorem avoids_trace (hs : Supports (cut G v) l) (σ : Key (cut G v).edge (lanePin x l) c → Bool) :
    Clauses.Avoids (traceTests G v x l f c) σ ↔
      ¬ Stuck5 G v x f (realize (cut G v).edge (lanePin x l) c σ) := by
  rw [traceTests,Clauses.avoids_iff,hits_iff,through_iff hs]
  rfl

def FirstExit (G : Graph V) (v : V) (x : Seat → V) (f : Ink → Color)
    (c : V → Color) (i : Nat) :=
  i < 5 ∧ (∀ j, j < i → blockedAt G v x f c j) ∧ ¬ blockedAt G v x f c i

theorem first_exit (clear : ¬ Stuck5 G v x f c) : ∃ i, FirstExit G v x f c i := by
  have go (n : Nat) (bound : n ≤ 5) (fail : ¬ ∀ i, i < n → blockedAt G v x f c i) :
      ∃ i, FirstExit G v x f c i := by
    induction n with
    | zero => exact (fail (by simp)).elim
    | succ n ih =>
      by_cases before : ∀ j, j < n → blockedAt G v x f c j
      · refine ⟨n,bound,before,fun h => fail ?_⟩
        intro i m
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ m) with e|rfl
        · exact before _ e
        · exact h
      · exact ih (by omega) before
  exact go 5 (Nat.le_refl _) clear

theorem first_wins (w : Wheel G v x) (hc : Good G v c)
    (ch : Chart (c ∘ x) p f) {i : Nat} (stop : FirstExit G v x f c i) : DoubleUse G v := by
  have h := Fixed.run5_chart w hc ch stop.2.1
  let a := run5 G v x f c i
  have read (j : Seat) : a (pos x (turn i) j) = paletteAt f i (Shadow.raw j) := h.read j
  have eq : a (pos x (turn i) p) = a (pos x (turn i) r) := (read p).trans (read r).symm
  exact gap_wins (w.view (turn i)) (pin := fun _ => True) (fun _ => trivial) eq
    ⟨a,Fixed.run5_good hc _ _ _,fun _ _ => rfl,stop.2.2⟩

end Xinghan.Twin
