import FifteenSphere

/-!
对本工程所有五轮场景，只问每条边放零点还是一点已经完备。
在保底程序里，穷尽的对象是标记。它不构成对任意输入都成功的证明。
-/

namespace Xinghan.Marked

open Xinghan.Reduction
open Xinghan.Ten (Face)
open Xinghan.Shadow (Seat)
open Xinghan.Joint

section
variable {E : Type} [DecidableEq E] {fs : List (Star E)}

def bitPool : List E → List (E → P)
  | [] => [bare]
  | x::s => (bitPool s).map (put x .z) ++ (bitPool s).map (put x .a)

theorem bitpool_complete (s : List E) (d : E → P) (h : Thin s d) : mask s d ∈ bitPool s := by
  induction s with
  | nil => simp [bitPool]; funext x; simp [mask,bare]
  | cons x s ih =>
    have t := ih (fun _ a => h _ (List.mem_cons_of_mem _ a))
    rw [mask_cons,bitPool]
    cases e : d x with
    | z => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,t,rfl⟩)
    | a => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,t,rfl⟩)
    | b => exact False.elim (h x List.mem_cons_self e)

theorem bitpool_thin (s : List E) (d : E → P) (h : d ∈ bitPool s) (e : E) : d e ≠ .b := by
  induction s generalizing d with
  | nil =>
    simp only [bitPool,List.mem_singleton] at h
    subst d; exact fun b => P.noConfusion b
  | cons x s ih =>
    rw [bitPool] at h
    rcases List.mem_append.mp h with l|l
    · obtain ⟨t,a,rfl⟩ := List.mem_map.mp l
      by_cases k : e = x
      · rw [k,put_at]; decide
      rw [put_off k]
      exact ih _ a
    obtain ⟨t,a,rfl⟩ := List.mem_map.mp l
    by_cases k : e = x
    · rw [k,put_at]; decide
    rw [put_off k]
    exact ih _ a

theorem bitpool_size (s : List E) : (bitPool s).length = 2^s.length := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [bitPool,List.length_append,List.length_map,ih,List.length_cons,
      Nat.pow_succ,Nat.mul_two]

def oneBuild (fs : List (Star E)) :=
  (bitPool (names fs)).find? (fun d => decide (parity (names fs) fs d = 1))

theorem oneBuild_sound {d : E → P} (h : oneBuild fs = some d) :
    score fs d = 1 ∧ ∀ e, dots (d e) ≤ 1 := by
  unfold oneBuild at h
  have t := List.find?_some h
  constructor
  · rw [score,← parity_eq _ (names_nodup fs) _ (names_cover fs)]
    exact of_decide_eq_true t
  intro e
  have k := bitpool_thin _ _ (List.mem_of_find?_eq_some h) e
  cases a : d e
  · decide
  · decide
  exact False.elim (k a)

theorem oneBuild_iff (n : NoLoop fs) (m : Paired fs) (b : NoBridge fs) (c : NoTheta fs) :
    (∃ d, oneBuild fs = some d) ↔ ∃ t, Proper fs t := by
  rw [← thin_iff n m b c]
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨i,j⟩ := oneBuild_sound hd
    refine ⟨d,fun e _ t => ?_,i⟩
    have := j e
    rw [t,dots] at this
    omega
  rintro ⟨d,a,h⟩
  cases e : oneBuild fs with
  | some t => exact ⟨_,rfl⟩
  | none =>
    have eq : parity (names fs) fs (mask (names fs) d) = 1 := by
      rw [parity_eq _ (names_nodup fs) _ (names_cover fs),Z,
        read_congr _ (test fs) (t := d) (by intro y hy; simp [mask,hy])]
      exact h
    have t := List.find?_eq_none.mp e _ (bitpool_complete _ _ a)
    simp [eq] at t

end

open Classical

variable {V : Type} {G : Graph V} {v : V} {Y : Seat → V} {s : List V}
  {fs : List (Face V)}

theorem one_scene (m : Completion.scene G s v Y fs) :
    DoubleUse G v ↔ ∃ d, oneBuild (web s v Y fs) = some d := by
  obtain ⟨a,b,c⟩ := web_checks m
  rw [oneBuild_iff b a c (web_no_theta m),scene_iff m,build_iff]

def BinaryGoal := ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
  (fs : List (Face V)), Completion.scene G s v Y fs →
    ∃ d, oneBuild (web s v Y fs) = some d

theorem four_iff_binary : FourColor ↔ BinaryGoal := by
  rw [Completion.four_iff_exit]
  constructor
  · intro h V G s v Y fs m
    exact (one_scene m).mp (h V G s v Y fs m)
  intro h V G s v Y fs m
  exact (one_scene m).mpr (h V G s v Y fs m)

end Xinghan.Marked
