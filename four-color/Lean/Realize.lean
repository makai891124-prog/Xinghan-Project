import Interior
import Orbit

/-!
# 同一底图上从一份完整着色得到五个相位

假设中心还不能补色。沿自适应换色规则从一份实际状态出发，
前五份状态已覆盖五个重复位置。每份状态都保有全部六对双色路。
这些结论不要求五步以后整张图的着色复原。
-/

namespace Xinghan.Fixed

open Xinghan.Reduction
open Xinghan.Shadow (Seat atSeat)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V}
  {l support : List V}

/-- 若任一旧着色有一对颜色的边界连接全部断开，即可换位空出其中一色。 -/
theorem linked_of_bad (w : Wheel G v x) (bad : ¬ DoubleUse G v) : AllLinked G v := by
  intro c hc a b ab
  apply Classical.byContradiction
  intro no
  have free : Kempe.Free (cut G v).edge c (G.edge v) a b := by
    apply (Kempe.free_iff_no_link ab).mpr
    exact fun i j vi vj ia jb path => no ⟨i,j,vi,vj,ia,jb,path⟩
  obtain ⟨_,closed,missing⟩ := free
  have kp : Kempe.Proper (cut G v).edge c := fun {_ _} e => hc _ _ e
  have switched := Kempe.swap_proper kp closed
  exact bad ((double_iff w.rim rfl).mpr (restore (fun _ _ e => switched e) missing))

/-- 每次都从当下状态读取重复位置并计算真实双色分量。 -/
noncomputable def followTicks (w : Wheel G v x) (hs : Supports (cut G v) l)
    (z : State G v l) : Nat → State G v l
  | 0 => z
  | n+1 => tick w hs (followTicks w hs z n)

theorem relative_phase (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) (j : Seat) :
    root w (followTicks w hs z (index j)) = atSeat (root w z) j := by
  have step (u : State G v l) : root w (tick w hs u) = atSeat (root w u) s :=
    (tick_read w hs bad u).1
  cases j <;> simp only [index,followTicks,step,Shadow.reindex] <;> rfl

theorem phaseWithin (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) (o : Seat) :
    ∃ n < 5, root w (followTicks w hs z n) = o := by
  let j := atSeat (Shadow.back (root w z)) o
  exact ⟨index j,index_lt j,(relative_phase w hs bad z j).trans (Shadow.redo _ _)⟩

theorem allPhases (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) : Interior.Phases G v x := by
  intro o
  obtain ⟨n,_,e⟩ := phaseWithin w hs bad z o
  let u := followTicks w hs z n
  have chart := actual w bad (followTicks w hs z n)
  rw [e] at chart
  exact ⟨u.val,ink w u,u.property.1,chart,Cuts.six_of_all (linked_of_bad w bad) u.property.1⟩

/-- 重新标定支撑表外的备用名字。删点图没有边接触这些名字。 -/
theorem state_of_coloring (hs : Supports (cut G v) l)
    (ok : Boundary.Colorable (cut G v).edge) : Nonempty (State G v l) := by
  classical
  obtain ⟨c,hc⟩ := ok
  let d := fun i => if i ∈ l then c i else (false,false)
  refine ⟨d,?_,fun i hi => ite_eq_right hi⟩
  intro i j e
  obtain ⟨mi,mj⟩ := hs.2 i j e
  simpa [d,mi,mj] using hc i j e

theorem criticalState (h : Critical G support) (w : Wheel G v x)
    (hs : Supports (cut G v) l) : Nonempty (State G v l) :=
  state_of_coloring hs (h.deleted (h.supp.2 _ _ (w.spoke p)).1)

/-- 极小反例情形下无需另假设状态存在。删去中心名，不带入额外四色因子。 -/
theorem criticalWitness (h : Critical G support) (w : Wheel G v x) :
    ∃ l : List V, Supports (cut G v) l ∧ v ∉ l ∧
      Nonempty (State G v l) ∧ Interior.Phases G v x := by
  classical
  have hs : Supports (cut G v) (support.erase v) := cut_support h.supp
  obtain ⟨z⟩ := criticalState h w hs
  have bad := h.no_double w.rim (Nat.le_refl 5)
  exact ⟨_,hs,h.supp.1.not_mem_erase,⟨z⟩,allPhases w hs bad z⟩

theorem criticalPhases (h : Critical G support) (w : Wheel G v x) : Interior.Phases G v x := by
  obtain ⟨_,_,_,_,ph⟩ := criticalWitness h w
  exact ph

end Xinghan.Fixed
