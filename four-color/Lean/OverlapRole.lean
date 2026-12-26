import Consequence

/-!
# 两对支撑的交点能扮演哪些角色

以 0、1、2、3、4 为换位时刻，以 0 至 5 为读数时刻。
先分析一个点的转移，再对同一底图中任一实际交点应用。
-/
namespace Xinghan.Fixed

open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Ink Seat)
open Xinghan.Shadow.Ink
open Xinghan.Roles (Step touched passive)

theorem from_d {i : Ink} {a : Prop} (h : Step D i a) : ¬ a ∧ i = B :=
  ⟨fun ha => (touched h ha).elim (fun e => nomatch e.1) (fun e => nomatch e.1),
    passive h (fun e => nomatch e) (fun e => nomatch e)⟩

theorem from_b {i : Ink} {a : Prop} (h : Step B i a) : ¬ a ∧ i = C :=
  ⟨fun ha => (touched h ha).elim (fun e => nomatch e.1) (fun e => nomatch e.1),
    passive h (fun e => nomatch e) (fun e => nomatch e)⟩

/-- 若时刻 1 触及，则不能落到 D，因为 D、B 会连续两步未触及。
    若时刻 1 未触及，则时刻 0 必以 C 触及，后续角色由此逐一确定。 -/
theorem overlap_trace {i j k l m n : Ink} {a b c d e : Prop}
    (h0 : Step i j a) (h1 : Step j k b) (h2 : Step k l c)
    (h3 : Step l m d) (h4 : Step m n e) (left : a ∨ b) (right : c ∨ d) :
    (b ∧ c ∧ j = A ∧ k = A ∧ l = A) ∨
    (a ∧ ¬ b ∧ ¬ c ∧ d ∧ ¬ e ∧ i = C ∧ j = D ∧ k = B ∧ l = C ∧ m = D ∧ n = B) := by
  have noD : k ≠ D := by
    rintro rfl
    obtain ⟨nc,rfl⟩ := from_d h2
    exact (from_b h3).1 (right.resolve_left nc)
  by_cases hb : b
  · rcases touched h1 hb with ⟨rfl,rfl⟩ | ⟨_,bad⟩
    · have hc : c := by
        apply Classical.byContradiction
        intro nc
        have hd : l = D := by simpa [Step,nc,Shadow.rev] using h2
        subst l
        exact (from_d h3).1 (right.resolve_left nc)
      rcases touched h2 hc with ⟨_,hl⟩ | ⟨bad,_⟩
      · exact .inl ⟨hb,hc,rfl,rfl,hl⟩
      · cases bad
    · exact False.elim (noD bad)
  · have ha := left.resolve_right hb
    rcases touched h0 ha with ⟨_,rfl⟩ | ⟨rfl,rfl⟩
    · exact False.elim (noD (by simpa [Step,hb,Shadow.rev] using h1))
    · obtain ⟨_,rfl⟩ := from_d h1
      obtain ⟨nc,rfl⟩ := from_b h2
      have hd := right.resolve_left nc
      rcases touched h3 hd with ⟨bad,_⟩ | ⟨_,rfl⟩
      · cases bad
      · obtain ⟨ne,hn⟩ := from_d h4
        exact .inr ⟨ha,hb,nc,hd,ne,rfl,rfl,rfl,rfl,rfl,hn⟩

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}

/-- 中间两次连续以 A 触及，角色在这两次换位之后仍是 A。 -/
def MiddleA (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) (u : V) : Prop :=
  let step := Xinghan.Return.run (tick w hs) z
  let tag := fun n => role w bad (step n) u
  Touched w (step 1) u ∧ Touched w (step 2) u ∧
  tag 1 = A ∧ tag 2 = A ∧ tag 3 = A

/-- 在 0、3 两次以 C 触及。第五步后真实色名统一对齐到初始边界，
    该点由初始的 C 色变成初始的 B 色。 -/
def RepeatC (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) (u : V) : Prop :=
  let step := Xinghan.Return.run (tick w hs) z
  let hit := fun n => Touched w (step n) u
  let tag := fun n => role w bad (step n) u
  hit 0 ∧ ¬ hit 1 ∧ ¬ hit 2 ∧ hit 3 ∧ ¬ hit 4 ∧
  tag 0 = C ∧ tag 1 = D ∧ tag 2 = B ∧ tag 3 = C ∧ tag 4 = D ∧ tag 5 = B ∧
  z.val u = ink w z C ∧ (aligned w hs bad z).val u = ink w z B

theorem classify_overlap (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) {u : V}
    (left : PairZone w hs z u) (right : PairZone w hs (tick w hs (tick w hs z)) u) :
    MiddleA w hs bad z u ∨ RepeatC w hs bad z u := by
  let t := tick w hs
  have go := fun y => role_step w hs bad y u
  have what := overlap_trace (go z) (go (t z)) (go (t (t z)))
    (go (t (t (t z)))) (go (t (t (t (t z))))) left right
  rcases what with mid | ⟨h0,h1,h2,h3,h4,r0,r1,r2,r3,r4,r5⟩
  · exact .inl mid
  · have mem := block_in_table w hs h0
    have old := (role_spec w bad z u).symm.trans (congrArg (ink w z) r0)
    have new := (aligned_in w hs bad z mem).trans (congrArg (ink w z) r5)
    exact .inr ⟨h0,h1,h2,h3,h4,r0,r1,r2,r3,r4,r5,old,new⟩

/-- 至少有一个圈外交点符合上面两种历程之一，不指定是哪一类。 -/
theorem overlap_role (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    ∃ u, ¬ G.edge v u ∧ (MiddleA w hs bad z u ∨ RepeatC w hs bad z u) := by
  obtain ⟨u,outside,left,right⟩ := overlap w hs bad z
  exact ⟨u,outside,classify_overlap w hs bad z left right⟩

end Xinghan.Fixed
