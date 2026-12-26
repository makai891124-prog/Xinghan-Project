import FiberJam

/-!
# 在初态顶点上检验交换之后的事件

R 从起点和有限边表的所有子集中取。先在原图上检查 R 内部的可达性，
再于每个顶点约束色对、起点和穿出 R 的边，便能识别当下的完整分量。
沿此分量把任意一张后态条件表拉回初态。即使起点不属于色对，空集也给出正确结果。
-/

namespace Xinghan.BitFiber

open Xinghan.Boundary (Color)
open Xinghan.Kempe (Adj Link Walk Closed switchAt Two paint flip palette palette_all)
open Classical

variable {V : Type} {E : V → V → Prop} {l : List V} {R : V → Prop}
  {c : V → Color} {u : V} {a b : Color}

def Rooted (E : V → V → Prop) (u : V) (R : V → Prop) :=
  ∀ i, R i → Walk E R u i

def regionTest (E : V → V → Prop) (a b : Color) (u : V) (R : V → Prop) : Box V :=
  fun i k =>
    (R i → k = a ∨ k = b) ∧
    (∀ j, R j → Adj E j i → k = a ∨ k = b → R i) ∧
    (i = u → k = a ∨ k = b → R i)

theorem exact_region :
    Rooted E u R ∧ Fits (regionTest E a b u R) c ↔ R = Link E c a b u := by
  constructor
  · rintro ⟨rooted,fits⟩
    have closed : Closed E c a b R :=
      ⟨fun {i} => (fits i).1, fun {j i} => (fits i).2.1 j⟩
    funext i
    apply propext
    constructor
    · exact fun hi => Fixed.stay_inside (rooted i hi) (fun _ w => closed.inside w.ends)
    · exact fun w => closed.follows ((fits u).2.2 rfl w.begins) w
  · rintro rfl
    exact ⟨fun _ w => Fixed.stay_inside w (fun _ h => h),
      fun _ => ⟨fun w => w.ends,fun _ w e h => w.step e h,
        fun eq h => by subst_vars; exact .start h⟩⟩

theorem region_mem (hs : EdgeTable E l) (c : V → Color) (a b : Color) (u : V) :
    Link E c a b u ∈ Fixed.subRegions (u :: l) := by
  apply Fixed.subRegions_mem
  intro i w
  cases w with
  | start => simp
  | step _ e _ => exact List.mem_cons_of_mem _ (adj_mem hs e).2

noncomputable def pullBox (E : V → V → Prop) (a b : Color) (u : V)
    (R : V → Prop) (B : Box V) : Box V :=
  fun i k => regionTest E a b u R i k ∧ B i (if R i then flip a b k else k)

theorem pullBox_iff (B : Box V) :
    Rooted E u R ∧ Fits (pullBox E a b u R B) c ↔
    R = Link E c a b u ∧ Fits B (switchAt E c a b u) := by
  constructor
  · rintro ⟨hr,h⟩
    have eq := exact_region.mp ⟨hr,show Fits (regionTest E a b u R) c from fun i => (h i).1⟩
    subst R
    exact ⟨rfl,fun i => (h i).2⟩
  · rintro ⟨rfl,hit⟩
    obtain ⟨rooted,ok⟩ := (exact_region (E := E) (c := c) (a := a) (b := b) (u := u)).mpr rfl
    exact ⟨rooted,fun i => ⟨ok i,hit i⟩⟩

noncomputable def pull (E : V → V → Prop) (l : List V) (a b : Color) (u : V)
    (L : List (Box V)) :=
  (Sieve.restrictTo (Fixed.subRegions (u :: l)) (Rooted E u)).flatMap
    fun R => L.map (pullBox E a b u R)

theorem pull_iff (hs : EdgeTable E l) (L : List (Box V)) (a b : Color) (u : V)
    (c : V → Color) :
    Sieve.hit (pull E l a b u L) Fits c ↔ Sieve.hit L Fits (switchAt E c a b u) := by
  rw [pull,some_iff]
  constructor
  · rintro ⟨R,m,T,k,h⟩
    obtain ⟨B,j,rfl⟩ := List.mem_map.mp k
    exact ⟨B,j,((pullBox_iff B).mp ⟨(Clauses.mem_restrict.mp m).2,h⟩).2⟩
  · rintro ⟨B,j,h⟩
    obtain ⟨rooted,fits⟩ := (pullBox_iff B).mpr ⟨rfl,h⟩
    exact ⟨_,Clauses.mem_restrict.mpr ⟨region_mem hs c a b u,rooted⟩,_,
      List.mem_map.mpr ⟨B,j,rfl⟩,fits⟩

open Xinghan.Shadow (Seat)
open Xinghan.Shadow.Seat

/-- 让四个端点色由当前实现自行给出。不假设互异，允许位置重合。 -/
noncomputable def now (E : V → V → Prop) (l : List V) (x : Seat → V) :=
  palette.flatMap fun A => palette.flatMap fun B =>
    palette.flatMap fun C => palette.flatMap fun D =>
    both (endsAt (x p) (x q) A B) (both (endsAt (x s) (x t) C D)
      (both (roads E l B C (x q) (x s)) (both (roads E l B D (x q) (x t))
        (touches E l A C D (x p) (x r)))))

theorem now_iff (hs : EdgeTable E l) (x : Seat → V) (c : V → Color) :
    Sieve.hit (now E l x) Fits c ↔ Jam E x c c := by
  simp only [now,some_iff,meet_iff,ends_iff,roads_iff hs,touches_iff hs]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,h⟩
    exact h
  · intro h
    exact ⟨_,palette_all (c (x p)),_,palette_all (c (x q)),_,palette_all (c (x s)),
      _,palette_all (c (x t)),⟨rfl,rfl⟩,⟨rfl,rfl⟩,h⟩

end Xinghan.BitFiber
