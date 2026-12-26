import EarlyRun

/-!
# 十步闭合的时刻集与三角面抵消

从两轮实际的五步受阻操作构造十步角色记录。每个顶点只保留 D 的时刻。
局部整数边权和三角剖分的有向边界证书分别作为明确的输入。
-/

namespace Xinghan.Ten

open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Boundary (Color)
open Xinghan.Reduction (Graph cut Supports)
open Xinghan.Fixed (Wheel Good Stuck5 runRole back5 turn)
open Classical

abbrev Time := Fin 10
abbrev Stamp := Time → Prop

def recent (U : Stamp) (i : Time) := U i ∨ U (i+1) ∨ U (i+2)
def Sparse (U : Stamp) := ∀ i, U i → ¬ U (i+1) ∧ ¬ U (i+2)
def Pair (U V : Stamp) := (∀ i, U i → ¬ V i) ∧ ∀ i, recent U i ∨ recent V i
def Triangle (U V W : Stamp) := Sparse U ∧ Sparse V ∧ Sparse W ∧ Pair U V ∧ Pair V W ∧ Pair W U

noncomputable def card (U : Stamp) := Sieve.count (List.finRange 10) U

def outer : Seat → Stamp
  | p => fun i => i = 2 ∨ i = 7
  | q => fun i => i = 4 ∨ i = 9
  | r => fun i => i = 1 ∨ i = 6
  | s => fun i => i = 3 ∨ i = 8
  | t => fun i => i = 0 ∨ i = 5

structure Lift (ω : Stamp → Stamp → Int) : Prop where
  skew : ∀ U V, ω U V = -ω V U
  flat : ∀ U V W, Triangle U V W → ω U V + ω V W + ω W U = 0
  rim : ∀ j, ω (outer j) (outer (Shadow.next j)) = 2


variable {U V W : Stamp}

noncomputable def mark (U : Stamp) (i : Time) : Nat := if U i then 1 else 0
noncomputable def window (U : Stamp) (i : Time) := mark U i + mark U (i+1) + mark U (i+2)

theorem two_ticks (i : Time) : i + 1 + 1 = i + 2 := by
  apply Fin.ext
  simp [Fin.val_add]

theorem mark_sum (U : Stamp) (L : List Time) :
    (L.map (mark U)).sum = Sieve.count L U := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,ih]
    by_cases h : U i <;> simp [mark,Sieve.count,Sieve.restrictTo,h,Nat.add_comm]

theorem sum_add (F G : Time → Nat) (L : List Time) :
    (L.map fun i => F i + G i).sum = (L.map F).sum + (L.map G).sum := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.map_cons,List.sum_cons,ih]; omega

/-- 仅把十个时钟位置循环平移一步。 -/
theorem sum_tick (F : Time → Nat) :
    ((List.finRange 10).map (fun i => F (i+1))).sum = ((List.finRange 10).map F).sum := by
  let tail : List Time := [1,2,3,4,5,6,7,8,9]
  have shift : ((List.finRange 10).map (fun i : Time => i+1)) = tail ++ [0] := rfl
  have base : List.finRange 10 = 0 :: tail := rfl
  change (((List.finRange 10).map (fun i : Time => i+1)).map F).sum = _
  rw [shift,base,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  rw [List.map_singleton,List.sum_singleton,Nat.add_comm]
  rfl

theorem window_sum (U : Stamp) :
    ((List.finRange 10).map (window U)).sum = 3 * card U := by
  have h := sum_tick (fun i => mark U (i+1))
  simp only [two_ticks] at h
  unfold window
  rw [sum_add,sum_add,h,sum_tick,mark_sum,card]
  omega

theorem recent_iff (U : Stamp) (i : Time) : recent U i ↔ 0 < window U i := by
  unfold recent window mark
  split <;> split <;> split <;> simp_all

theorem Sparse.at_most (h : Sparse U) (i : Time) : window U i ≤ 1 := by
  unfold window mark
  by_cases a : U i
  · simp [a,(h i a).1,(h i a).2]
  by_cases b : U (i+1)
  · have c := (h _ b).1
    rw [two_ticks] at c
    simp [a,b,c]
  simp [a,b]
  split <;> decide

theorem sum_le (F : Time → Nat) (n : Nat) (bound : ∀ i, F i ≤ n) (L : List Time) :
    (L.map F).sum ≤ L.length * n := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := bound i
    omega

theorem le_sum (F : Time → Nat) (n : Nat) (bound : ∀ i, n ≤ F i) (L : List Time) :
    L.length * n ≤ (L.map F).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := bound i
    omega

theorem Sparse.upper (h : Sparse U) : card U ≤ 3 := by
  have k := sum_le _ _ h.at_most (List.finRange 10)
  rw [window_sum,List.length_finRange] at k
  omega

theorem Pair.cover (h : Pair U V) (i : Time) : 1 ≤ window U i + window V i := by
  have eq := h.2 i
  rw [recent_iff,recent_iff] at eq
  omega

theorem Pair.four (h : Pair U V) : 4 ≤ card U + card V := by
  have k := le_sum _ _ h.cover (List.finRange 10)
  rw [sum_add,window_sum,window_sum,List.length_finRange] at k
  omega

theorem Pair.positive (h : Pair U V) (hv : Sparse V) : 0 < card U := by
  have := h.four
  have := hv.upper
  omega

theorem Triangle.seven (h : Triangle U V W) : 7 ≤ card U + card V + card W := by
  obtain ⟨_,_,_,a,b,c⟩ := h
  have low (i : Time) : 2 ≤ window U i + window V i + window W i := by
    have := a.cover i
    have := b.cover i
    have := c.cover i
    omega
  have k := le_sum _ _ low (List.finRange 10)
  rw [sum_add,sum_add,window_sum,window_sum,window_sum,List.length_finRange] at k
  omega

theorem Triangle.triple (h : Triangle U V W) : card U = 3 ∨ card V = 3 ∨ card W = 3 := by
  have := h.seven
  have := h.1.upper
  have := h.2.1.upper
  have := h.2.2.1.upper
  omega


theorem Sparse.gaps (sp : Sparse U) (L : List Time) :
    Sieve.count L (fun i => ¬ recent U i) + (L.map (window U)).sum = L.length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have edge : Sieve.count (i :: L) (fun j => ¬ recent U j) =
        Sieve.count L (fun j => ¬ recent U j) + (if recent U i then 0 else 1) := by
      by_cases h : recent U i <;> simp [Sieve.count,Sieve.restrictTo,h]
    have le := sp.at_most i
    rw [edge,List.map_cons,List.sum_cons,List.length_cons,recent_iff]
    split <;> omega

theorem Sparse.one_gap (sp : Sparse U) (n : 3 ≤ card U) :
    ∃ w : Time, ∀ i : Time, recent U i ↔ i ≠ w := by
  let L := Sieve.restrictTo (List.finRange 10) (fun i => ¬ recent U i)
  have len : L.length = 1 := by
    have := sp.gaps (List.finRange 10)
    rw [window_sum,List.length_finRange] at this
    change L.length + 3 * card U = 10 at this
    omega
  have mem (i : Time) : i ∈ L ↔ ¬ recent U i := by
    simp [L,Sieve.restrictTo]
  obtain ⟨w,eq⟩ := List.length_eq_one_iff.mp len
  refine ⟨w,fun i => ?_⟩
  have k := mem i
  rw [eq,List.mem_singleton] at k
  exact ⟨fun h e => k.mp e h,fun ne => byContradiction fun no => ne (k.mpr no)⟩

theorem tick_assoc (a b c : Time) : a + b + c = a + (b + c) := by
  apply Fin.ext
  simp [Fin.val_add,Nat.add_assoc]

theorem Sparse.shift (sp : Sparse U) (j : Time) : Sparse (fun i => U (j+i)) := by
  intro i h
  simpa only [tick_assoc] using sp (j+i) h

theorem shifted_recent (U : Stamp) (j i : Time) :
    recent (fun k => U (j+k)) i ↔ recent U (j+i) := by simp only [recent,tick_assoc]

theorem Sparse.centered (sp : Sparse U) (gap : ∀ i, recent U i ↔ i ≠ 4) :
    ∀ i, U i ↔ i = 7 ∨ i = 0 ∨ i = 3 := by
  have empty : ¬ (U 4 ∨ U 5 ∨ U 6) := fun h => (gap 4).mp h rfl
  have g : ¬ U 4 ∧ ¬ U 5 ∧ ¬ U 6 := by simpa only [not_or] using empty
  have mid : U 3 ∨ U 4 ∨ U 5 := (gap 3).mpr (by decide)
  have left : U 3 := mid.resolve_right (not_or.mpr ⟨g.1,g.2.1⟩)
  have tail : U 5 ∨ U 6 ∨ U 7 := (gap 5).mpr (by decide)
  have right : U 7 := (tail.resolve_left g.2.1).resolve_left g.2.2
  have wrap : U 8 ∨ U 9 ∨ U 0 := (gap 8).mpr (by decide)
  have hi : ¬ U 8 ∧ ¬ U 9 := sp 7 right
  have root : U 0 := (wrap.resolve_left hi.1).resolve_left hi.2
  have lo : ¬ U 1 ∧ ¬ U 2 := sp 0 root
  intro i
  constructor
  · intro h
    have out (j) (off : ¬ U j) : i.val ≠ j.val := fun e => off (Fin.ext e ▸ h)
    have a := out 1 lo.1
    have b := out 2 lo.2
    have c := out 4 g.1
    have d := out 5 g.2.1
    have e := out 6 g.2.2
    have f := out 8 hi.1
    have k := out 9 hi.2
    simp only [Fin.ext_iff]
    omega
  · rintro (rfl|rfl|rfl)
    · exact right
    · exact root
    · exact left

/-- 三个 D 共占九个三时刻位置。唯一一个空窗给出平移的原点。 -/
theorem Sparse.triad (sp : Sparse U) (n : 3 ≤ card U) :
    ∃ j : Time, ∀ i : Time, U (j+i) ↔ i = 7 ∨ i = 0 ∨ i = 3 := by
  obtain ⟨w,gap⟩ := sp.one_gap n
  let j := w + 6
  have key (i : Time) : j+i = w ↔ i = 4 := by
    unfold j
    simp only [Fin.ext_iff,Fin.val_add]
    omega
  refine ⟨j,(sp.shift j).centered ?_⟩
  intro i
  rw [shifted_recent,gap]
  exact not_congr (key i)


end Xinghan.Ten
