import Consequence

/-!
# 固定完整有名边界以后，五步诱导无不动点的置换

每一份实现的后继仍在原来的边界类中。还要证明后继不会合流。
同一份边界足够恢复两条轨道起步时的色名，随后可以逐步退回。
-/

namespace Xinghan.Fixed

open Xinghan.Reduction
open Xinghan.Shadow (Seat Ink Chart atSeat next raw tau)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Walk Two)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {o : Seat} {f : Ink → Color} {c : V → Color}

theorem aligned_inj (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (y z : State G v l)
    (eq : aligned w hs bad y = aligned w hs bad z) : y = z := by
  have same := aligned_rim w hs bad y
  rw [eq, aligned_rim] at same
  have old := actual w bad z
  rw [same] at old
  have equal := (chart_unique (actual w bad y) old).2
  have names := (lap_read w hs bad y).2
  rw [equal, ← (lap_read w hs bad z).2] at names
  apply Return.run_inj (tick_inj w hs bad) 5 y z
  change lap (tick w hs) y = lap (tick w hs) z
  apply Subtype.ext
  funext u
  by_cases mem : u ∈ l
  · have e := congrArg (fun a : State G v l => a.val u) eq
    change (aligned w hs bad y).val u = (aligned w hs bad z).val u at e
    rw [aligned_in w hs bad y mem, aligned_in w hs bad z mem, equal] at e
    have key := (actual w bad z).separate e
    rw [← role_spec w bad (lap (tick w hs) y) u,← role_spec w bad (lap (tick w hs) z) u,
      key,names]
  · exact ((lap (tick w hs) y).property.2 u mem).trans
      ((lap (tick w hs) z).property.2 u mem).symm

theorem aligned_cycle (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    ∃ n, 2 ≤ n ∧ Return.run (aligned w hs bad) z n = z := by
  obtain ⟨_,_,total⟩ := finite_states G v l
  obtain ⟨n,h,_,ret⟩ := Return.return_bounded (aligned_inj w hs bad) total z
  have ne : n ≠ 1 := by
    rintro rfl
    exact aligned_ne w hs bad z ret
  exact ⟨n,by omega,ret⟩

theorem aligned_onto (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    ∃ y, aligned w hs bad y = z := by
  obtain ⟨n,h,ret⟩ := aligned_cycle w hs bad z
  cases n with
  | zero => omega
  | succ n => exact ⟨_,ret⟩

/-- 后继和前驱都落在这同一个有名边界类。 -/
theorem fixed_boundary_permutation (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) :
    ∃ F : State G v l → State G v l, Function.Injective F ∧
      (∀ z, ∃ y, F y = z) ∧ (∀ z, (F z).val ∘ x = z.val ∘ x) ∧ (∀ z, F z ≠ z) :=
  ⟨aligned w hs bad,fun {_ _} => aligned_inj w hs bad _ _,aligned_onto w hs bad,
    aligned_rim w hs bad,aligned_ne w hs bad⟩

/-- 无须强求整份着色唯一。若某条 BC 路上圈外的旧 C 点全部被边界固定，便够了。 -/
theorem win_of_pinned_path (w : Wheel G v x) (hs : Supports (cut G v) l)
    (z : State G v l) {F : V → V → Prop} (sub : ∀ a b, F a b → (cut G v).edge a b)
    (path : Link F z.val (ink w z B) (ink w z C) (pos x (root w z) q) (pos x (root w z) s))
    (pinned : ∀ d : State G v l, d.val ∘ x = z.val ∘ x →
      ∀ u, ¬ G.edge v u → z.val u = ink w z C →
        Link F z.val (ink w z B) (ink w z C) (pos x (root w z) s) u → d.val u = z.val u) :
    DoubleUse G v := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨u,_,outside,_,ec,ne,seen⟩ := aligned_every w hs bad z sub path
  exact ne (pinned _ (aligned_rim w hs bad z) u outside ec seen)

end Xinghan.Fixed
