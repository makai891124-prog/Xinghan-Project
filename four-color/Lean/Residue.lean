import Realize
import Circuit
import Roles

/-!
# 五步以后，消去全局色名仍留下什么

若没有双重复用，第一步触及的旧 C 点截断所有旧 BC 路。
这些实点没有一个能在五步后重新担任 C。这是对同一底图上每条路的约束。
-/

namespace Xinghan.Fixed

open Xinghan.Reduction
open Xinghan.Shadow (Seat Ink Chart atSeat next raw tau)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Walk Two)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {o : Seat} {f : Ink → Color} {c : V → Color}

/-- 点的相对色名，每一步按当下的五邻点读回。 -/
noncomputable def role (w : Wheel G v x) (bad : ¬ DoubleUse G v)
    (z : State G v l) (u : V) : Ink :=
  Classical.choose (named (actual w bad z) (z.val u))

theorem role_spec (w : Wheel G v x) (bad : ¬ DoubleUse G v)
    (z : State G v l) (u : V) : ink w z (role w bad z u) = z.val u :=
  Classical.choose_spec (named (actual w bad z) (z.val u))

theorem role_at (w : Wheel G v x) (bad : ¬ DoubleUse G v) (z : State G v l)
    (j : Seat) : role w bad z (pos x (root w z) j) = raw j :=
  (actual w bad z).separate ((role_spec w bad z _).trans ((actual w bad z).read j))

theorem role_step (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) (u : V) :
    Roles.Step (role w bad z u) (role w bad (tick w hs z) u) (Touched w z u) := by
  have old := actual w bad z
  have val := role_spec w bad (tick w hs z) u
  rw [(tick_read w hs bad z).2] at val
  change ink w z (tau _) = Kempe.paint z.val (ink w z A) (ink w z C) (Touched w z) u at val
  unfold Roles.Step
  split
  next hit =>
    rw [Kempe.paint_in hit] at val
    rcases hit.ends with a|c
    · rw [a,Kempe.flip_left] at val
      exact .inl ⟨old.separate ((role_spec w bad z u).trans a),
        Shadow.tau_inj (y := A) (old.separate val)⟩
    · rw [c,Kempe.flip_right] at val
      exact .inr ⟨old.separate ((role_spec w bad z u).trans c),
        Shadow.tau_inj (y := D) (old.separate val)⟩
  next miss =>
    rw [Kempe.paint_out miss, ← role_spec w bad z u] at val
    exact Shadow.tau_inj ((old.separate val).trans (Shadow.tau_rev _).symm)

theorem lost_c (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) (u : V)
    (hit : Touched w z u) (old : z.val u = ink w z C) :
    role w bad (lap (tick w hs) z) u ≠ C := by
  intro back
  let step := tick w hs
  have eq := (actual w bad z).separate ((role_spec w bad z u).trans old)
  have go := fun y => role_step w hs bad y u
  have last := go (step (step (step (step z))))
  change Roles.Step _ (role w bad (lap (tick w hs) z) u) _ at last
  rw [back,← eq] at last
  have diff := Roles.never_c (go z) (go _) (go _) (go _) last hit
  exact nomatch eq.symm.trans diff

/-- 在旧 BC 分量的某条具体路中，从 s 侧遇到的第一处被换色的顶点。
相邻点 y 位于下一次换色的分量。 -/
def Seam (w : Wheel G v x) (hs : Supports (cut G v) l) (z : State G v l)
    (F : V → V → Prop) (y u : V) : Prop :=
  Kempe.Adj F y u ∧ Touched w (tick w hs z) y ∧ Touched w z u ∧
  z.val u = ink w z C ∧ ¬ G.edge v u ∧
  Link F z.val (ink w z B) (ink w z C) (pos x (root w z) s) u

theorem seam_or_next (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l)
    {F : V → V → Prop} (sub : ∀ a b, F a b → (cut G v).edge a b)
    {i : V} (path : Link F z.val (ink w z B) (ink w z C) (pos x (root w z) s) i) :
    (∃ y u, Seam w hs z F y u) ∨ Touched w (tick w hs z) i := by
  have ch := actual w bad z
  have start : Touched w (tick w hs z) (pos x (root w z) s) := by
    have h := (touched_seat w bad (tick w hs z) p).mpr rfl
    rw [(tick_read w hs bad z).1] at h
    exact h
  induction path with
  | start => exact .inr start
  | @step y u prev e hu ih =>
    rcases ih with found|hy
    · exact .inl found
    by_cases hit : Touched w z u
    · have ec : z.val u = ink w z C := by
        rcases hu with hb|hc
        · rcases hit.ends with ha|hc
          · exact nomatch ch.separate (hb.symm.trans ha)
          · exact hc
        · exact hc
      have outside : ¬ G.edge v u := by
        intro h
        have loc := (Interior.singles w ch h).2 ec
        rw [loc] at hit
        exact nomatch (touched_seat w bad z s).mp hit
      exact .inl ⟨y,u,e,hy,hit,ec,outside,prev.step e hu⟩
    · have stay : (tick w hs z).val u = z.val u :=
        Kempe.paint_out (U := Touched w z) (a := ink w z A) (b := ink w z C) hit
      refine .inr (hy.step (e.imp (sub _ _) (sub _ _)) ?_)
      unfold Two
      rw [stay, (tick_read w hs bad z).2]
      exact hu.symm

theorem seam (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l)
    {F : V → V → Prop} (sub : ∀ a b, F a b → (cut G v).edge a b)
    (path : Link F z.val (ink w z B) (ink w z C) (pos x (root w z) q) (pos x (root w z) s)) :
    ∃ y u, Seam w hs z F y u :=
  (seam_or_next w hs bad z sub (reverse_walk path)).resolve_right (touch_miss w hs bad z)

theorem old_route (w : Wheel G v x) (bad : ¬ DoubleUse G v) (z : State G v l) :
    Link (cut G v).edge z.val (ink w z B) (ink w z C) (pos x (root w z) q)
      (pos x (root w z) s) :=
  Interior.route w (actual w bad z) (Cuts.six_of_all (linked_of_bad w bad) z.property.1)

/-- 第五步后将色名按初始边界统一对齐，只在支撑表中操作。 -/
noncomputable def aligned (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) : State G v l := by
  classical
  let a := lap (tick w hs) z
  let d (u : V) := if u ∈ l then ink w z (role w bad a u) else (false,false)
  refine ⟨d,?_,fun i hi => ite_eq_right hi⟩
  intro i j e eq
  have mem := hs.2 _ _ e
  simp only [d,mem.1,mem.2,↓reduceIte] at eq
  have same := (actual w bad z).separate eq
  exact a.property.1 _ _ e (by rw [← role_spec w bad a i,← role_spec w bad a j,same])

theorem aligned_in (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) {u : V} (mem : u ∈ l) :
    (aligned w hs bad z).val u = ink w z (role w bad (lap (tick w hs) z) u) := by
  classical
  exact ite_eq_left mem

theorem aligned_rim (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    (aligned w hs bad z).val ∘ x = z.val ∘ x := by
  funext i
  simp only [Function.comp_apply,aligned_in w hs bad z (in_table w hs i)]
  let j := atSeat (Shadow.back (root w z)) i
  have back : pos x (root w z) j = x i := congrArg x (Shadow.redo (root w z) i)
  have k := role_at w bad (lap (tick w hs) z) j
  rw [(lap_read w hs bad z).1,back] at k
  rw [k,← back]
  exact ((actual w bad z).read j).symm

/-- 一次统一对齐所得的同一份 d，同时切开所有旧 BC 路。
    任意 F 可以只保留一条路的边。 -/
theorem aligned_every (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l)
    {F : V → V → Prop} (sub : ∀ a b, F a b → (cut G v).edge a b)
    (path : Link F z.val (ink w z B) (ink w z C) (pos x (root w z) q) (pos x (root w z) s)) :
    ∃ u, u ∈ l ∧ ¬ G.edge v u ∧ Touched w z u ∧ z.val u = ink w z C ∧
      (aligned w hs bad z).val u ≠ z.val u ∧
      Link F z.val (ink w z B) (ink w z C) (pos x (root w z) s) u := by
  obtain ⟨_,u,_,_,hit,ec,outside,route⟩ := seam w hs bad z sub path
  have mem := block_in_table w hs hit
  refine ⟨u,mem,outside,hit,ec,?_,route⟩
  rw [aligned_in w hs bad z mem,ec]
  exact fun eq => lost_c w hs bad z u hit ec ((actual w bad z).separate eq)

theorem aligned_ne (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) : aligned w hs bad z ≠ z := by
  obtain ⟨u,_,_,_,_,ne,_⟩ := aligned_every w hs bad z (fun _ _ e => e) (old_route w bad z)
  exact fun eq => ne (congrArg (fun y : State G v l => y.val u) eq)

theorem second (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    ∃ d : State G v l, d.val ∘ x = z.val ∘ x ∧ d ≠ z :=
  ⟨_,aligned_rim w hs bad z,aligned_ne w hs bad z⟩

/-- 因而只要找到任意一个有唯一延拓的可实现有名边界，就可以补回中心。 -/
theorem win_of_unique (w : Wheel G v x) (hs : Supports (cut G v) l)
    (z : State G v l) (unique : ∀ d : State G v l, d.val ∘ x = z.val ∘ x → d = z) :
    DoubleUse G v := by
  apply Classical.byContradiction
  intro bad
  exact aligned_ne w hs bad z (unique _ (aligned_rim w hs bad z))

end Xinghan.Fixed
