import Orbit

/-!
# 有名边界和完整状态的回返

假设指定五轮不能实现二次复用。边界的最小正周期是 20。
完整着色也会回返，其周期可能是 20 的更大倍数。
以下均为条件命题，没有假定或声称存在满足这些条件的反例。
-/

namespace Xinghan.Return

open Xinghan.Fixed Xinghan.Reduction
open Xinghan.Shadow (Seat Ink tau Chart atSeat)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink

variable {X V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}

def run (f : X → X) (z : X) : Nat → X
  | 0 => z
  | n+1 => f (run f z n)

theorem run_add (f : X → X) (z : X) (m n : Nat) :
    run f z (m+n) = run f (run f z m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,run,ih,run]

theorem run_head (f : X → X) (z : X) (n : Nat) :
    run f (f z) n = run f z (n+1) := by
  rw [Nat.add_comm n 1,run_add]
  rfl

theorem run_inj {f : X → X} (inj : ∀ a b, f a = f b → a = b)
    (n : Nat) (a b : X) (same : run f a n = run f b n) : a = b := by
  induction n with
  | zero => exact same
  | succ n ih => exact ih (inj _ _ same)

/-- 若出现重复，单射可把它逐步退回到初态。若一直没有重复，
    取清单长度加一的前缀就超过清单容量。 -/
theorem return_bounded {f : X → X} (inj : ∀ a b, f a = f b → a = b)
    {all : List X} (total : ∀ y, y ∈ all) (z : X) :
    ∃ n, 0 < n ∧ n ≤ all.length ∧ run f z n = z := by
  apply Classical.byContradiction
  intro no
  have apart (i j : Nat) (lt : i < j) (le : j ≤ all.length)
      (same : run f z i = run f z j) : False := by
    have eq : run f (run f z (j-i)) i = run f z i := by
      rw [← run_add,Nat.sub_add_cancel (Nat.le_of_lt lt)]
      exact same.symm
    exact no ⟨j-i,by omega,by omega,run_inj inj i _ _ eq⟩
  let xs := List.range (all.length+1)
  have unique : (xs.map (run f z)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (show xs.Nodup from List.nodup_range)
    intro i j hi hj ne same
    have ni := List.mem_range.mp hi
    have nj := List.mem_range.mp hj
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact apart i j lt (by omega) same
    · exact apart j i gt (by omega) same.symm
  have bound := unique.length_le_of_subset (show xs.map (run f z) ⊆ all from
    fun {_} _ => total _)
  rw [List.length_map,List.length_range] at bound
  exact Nat.not_succ_le_self _ bound

def inkIndex : Ink → Nat
  | A => 0
  | C => 1
  | B => 2
  | D => 3

theorem inkIndex_tau (j : Ink) : inkIndex (tau j) = (inkIndex j + 1) % 4 := by
  cases j <;> rfl

theorem index_inj : Function.Injective index := by
  let pick : Nat → Seat := fun n =>
    match n with
    | 0 => p | 1 => s | 2 => q | 3 => t | _ => r
  have back (i) : pick (index i) = i := by cases i <;> rfl
  intro i j e
  exact (back i).symm.trans ((congrArg pick e).trans (back j))

theorem inkIndex_inj : Function.Injective inkIndex := by
  let pick : Nat → Ink := fun n =>
    match n with
    | 0 => A | 1 => C | 2 => B | _ => D
  have back (i) : pick (inkIndex i) = i := by cases i <;> rfl
  intro i j e
  exact (back i).symm.trans ((congrArg pick e).trans (back j))

theorem position_phase (i : Seat) (n : Nat) :
    index (run jump i n) = (index i + n) % 5 := by
  induction n with
  | zero => exact (Nat.mod_eq_of_lt (index_lt i)).symm
  | succ n ih =>
    rw [run,index_jump,ih]
    omega

theorem label_phase (i : Ink) (n : Nat) :
    inkIndex (run tau i n) = (inkIndex i + n) % 4 := by
  induction n with
  | zero =>
    have lt : inkIndex i < 4 := by cases i <;> simp [inkIndex]
    exact (Nat.mod_eq_of_lt lt).symm
  | succ n ih =>
    rw [run,inkIndex_tau,ih]
    omega

theorem position_iff (i : Seat) (n : Nat) : run jump i n = i ↔ 5 ∣ n := by
  have lt := index_lt i
  constructor
  · intro e
    have h := position_phase i n
    rw [e] at h
    omega
  · intro h
    apply index_inj
    rw [position_phase]
    omega

theorem label_iff (i : Ink) (n : Nat) : run tau i n = i ↔ 4 ∣ n := by
  have lt : inkIndex i < 4 := by cases i <;> simp [inkIndex]
  constructor
  · intro e
    have h := label_phase i n
    rw [e] at h
    omega
  · intro h
    apply inkIndex_inj
    rw [label_phase]
    omega

/-- 每一步都由完整着色计算。两个相位只是这个实际过程的读出。 -/
theorem read_run (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) (n : Nat) :
    root w (run (tick w hs) z n) = run jump (root w z) n ∧
    ∀ i, ink w (run (tick w hs) z n) i = ink w z (run tau i n) := by
  induction n with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨seat,name⟩ := tick_read w hs bad (run (tick w hs) z n)
    constructor
    · exact seat.trans (congrArg jump ih.1)
    · intro i
      have h := congrFun name i
      rw [Function.comp_apply,ih.2,run_head] at h
      exact h

theorem same_chart_iff (w : Wheel G v x) (bad : ¬ DoubleUse G v)
    (z y : State G v l) :
    z.val ∘ x = y.val ∘ x ↔ root w z = root w y ∧ ink w z = ink w y := by
  have hz := actual w bad z
  have hy := actual w bad y
  constructor
  · intro eq
    rw [eq] at hz
    exact chart_unique hz hy
  · rintro ⟨er,ei⟩
    rw [er,ei] at hz
    funext j
    let k := atSeat (Shadow.back (root w y)) j
    have e : atSeat (root w y) k = j := Shadow.redo _ _
    rw [← e,hz.read k,hy.read k]

/-- 保留五个固定地点及其真实色名，边界复原恰好发生在 20 的倍数步。
    只认重复位置时所需的是 5 的倍数；色名相位另需 4 的倍数。 -/
theorem boundary_iff (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) (n : Nat) :
    (run (tick w hs) z n).val ∘ x = z.val ∘ x ↔ 20 ∣ n := by
  obtain ⟨pr,nm⟩ := read_run w hs bad z n
  rw [same_chart_iff w bad,pr,position_iff]
  constructor
  · rintro ⟨p5,eq⟩
    have fixed := (actual w bad z).separate ((nm A).symm.trans (congrFun eq A))
    have p4 := (label_iff A n).mp fixed
    omega
  · intro p20
    refine ⟨by omega,?_⟩
    funext i
    rw [nm,(label_iff i n).mpr (by omega)]

theorem full_dvd (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) (n : Nat)
    (eq : run (tick w hs) z n = z) : 20 ∣ n :=
  (boundary_iff w hs bad z n).mp (by rw [eq])

/-- 对完整状态保留“有回返”的上界，不能把 20 步边界复原当成内部也复原。 -/
theorem full_bounded (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l)
    {all : List (State G v l)} (total : ∀ a, a ∈ all) :
    ∃ k, 0 < k ∧ 20 * k ≤ all.length ∧ run (tick w hs) z (20 * k) = z := by
  obtain ⟨n,pos,le,eq⟩ := return_bounded (tick_inj w hs bad) total z
  obtain ⟨k,rfl⟩ := full_dvd w hs bad z n eq
  exact ⟨k,by omega,le,eq⟩

theorem full_return (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    ∃ k, 0 < k ∧ run (tick w hs) z (20 * k) = z := by
  obtain ⟨_,_,total⟩ := finite_states G v l
  obtain ⟨k,pos,_,eq⟩ := full_bounded w hs bad z total
  exact ⟨k,pos,eq⟩

end Xinghan.Return
