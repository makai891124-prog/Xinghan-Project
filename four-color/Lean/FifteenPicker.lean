import FifteenSynthesis
import FifteenBinary

/-!
最高次项选择器。没有读入着色的参数，也无需枚举所有分配到边上的圆点。
朴素实现仍有指数代价，适合审计定义和证明，压缩版程序另行给出。
-/

namespace Xinghan.Marked
open Q

variable {n : Nat} {E : Type}

def cubes : (n : Nat) → List (Cube n)
  | 0 => [.nil]
  | n+1 => (cubes n).map (.cons false) ++ (cubes n).map (.cons true)

theorem cubes_all (x : Cube n) : x ∈ cubes n := by
  induction x with
  | nil => simp [cubes]
  | cons b t ih =>
    rw [cubes,List.mem_append]
    cases b
    · exact .inl (List.mem_map.mpr ⟨_,ih,rfl⟩)
    exact .inr (List.mem_map.mpr ⟨_,ih,rfl⟩)

def best (f : ANF n) : List (Cube n) → Option (Cube n)
  | [] => none
  | x::xs => match best f xs with
    | none => if f x then some x else none
    | some y => if f x && decide (omitted x ≤ omitted y) then some x else some y

theorem best_spec (f : ANF n) (l : List (Cube n)) :
    match best f l with
    | none => ∀ x ∈ l, f x ≠ true
    | some x => f x = true ∧ ∀ y ∈ l, f y = true → omitted x ≤ omitted y := by
  induction l with
  | nil => simp [best]
  | cons x l ih =>
    rw [best]
    cases t : best f l with
    | none =>
      rw [t] at ih
      cases h : f x <;> simp only [h,Bool.false_eq_true,↓reduceIte,List.mem_cons] <;> grind
    | some y =>
      rw [t] at ih
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.mem_cons]
      split <;> grind

def pick (f : ANF n) := best f (cubes n)

theorem pick_top {f : ANF n} {x : Cube n} (h : pick f = some x) : Top f x := by
  have r := best_spec f (cubes n)
  unfold pick at h
  rw [h] at r
  exact ⟨r.1,fun y => r.2 y (cubes_all y)⟩

theorem pick_iff (f : ANF n) : (∃ x, pick f = some x) ↔ ∃ x, Top f x := by
  constructor
  · rintro ⟨x,e⟩
    exact ⟨x,pick_top e⟩
  rintro ⟨x,h⟩
  cases t : pick f with
  | some y => exact ⟨y,rfl⟩
  | none =>
    have r := best_spec f (cubes n)
    unfold pick at t
    rw [t] at r
    exact False.elim (r x (cubes_all x) h.1)

variable [DecidableEq E] {fs : List (Star E)}

def chartPick (fs : List (Star E)) (v : Star E) (vs : Sites E n) :=
  (pick (chart (names fs) fs v vs)).map (fun x => tilt v .a (ink vs (complement x)))

theorem chartPick_ok {v : Star E} (hv : v ∈ fs) {vs : Sites E n} (o : onGraph fs vs)
    {d : E → P} (h : chartPick fs v vs = some d) : score fs d = 1 := by
  obtain ⟨x,t,rfl⟩ := Option.map_eq_some_iff.mp h
  exact (optimal_probe _ (names_nodup fs) (names_cover fs) v hv vs o (pick_top t)).1

theorem chartPick_iff {v : Star E} (hv : v ∈ fs) {vs : Sites E n} (o : onGraph fs vs)
    (m : Determines fs (.cons v vs)) :
    (∃ d, chartPick fs v vs = some d) ↔ ∃ c, Proper fs c := by
  rw [← chart_iff _ (names_nodup fs) (names_cover fs) v hv vs o m,← pick_iff]
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨x,t,_⟩ := Option.map_eq_some_iff.mp h
    exact ⟨x,t⟩
  rintro ⟨x,t⟩
  rw [chartPick,t]
  exact ⟨_,rfl⟩

def construct : List (Star E) → Option (E → P)
  | [] => some bare
  | v::gs => chartPick (v::gs) v (selectAll gs)

theorem construct_ok (fs : List (Star E)) {d : E → P}
    (h : construct fs = some d) : score fs d = 1 := by
  cases fs with
  | nil =>
    rw [construct,Option.some.injEq] at h
    rw [← h]; rfl
  | cons v gs =>
    exact chartPick_ok List.mem_cons_self
      (all_in _ gs fun _ u => List.mem_cons_of_mem _ u) h

theorem construct_iff (fs : List (Star E)) :
    (∃ d, construct fs = some d) ↔ ∃ c, Proper fs c := by
  cases fs with
  | nil => exact ⟨fun _ => ⟨bare,by simp [Proper]⟩,fun _ => ⟨bare,rfl⟩⟩
  | cons v gs =>
    exact chartPick_iff List.mem_cons_self
      (all_in _ gs fun _ u => List.mem_cons_of_mem _ u) (all_determine (v::gs))

open Classical
open Xinghan.Reduction
open Xinghan.Ten (Face)
open Xinghan.Shadow (Seat)
open Xinghan.Joint

def ProbeGoal := ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
  (fs : List (Face V)), Completion.scene G s v Y fs →
    ∃ d, construct (web s v Y fs) = some d

theorem four_iff_probe : FourColor ↔ ProbeGoal := by
  rw [four_iff_build]
  unfold MarkedGoal ProbeGoal
  simp only [construct_iff,build_iff]

end Xinghan.Marked
