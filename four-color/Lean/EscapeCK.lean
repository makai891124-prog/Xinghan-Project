import CheckMove

/-!
# 从同一初态改变第二个动作

保留第一步。第二步从 0 出发，交换颜色 2、3，整个分量沿 0—4—3。
第三步从 2 出发交换 0、2，整个分量是单点。其余点的颜色均由上一步继承。
-/

namespace Xinghan.Corona

/-- 外圈从 21023 变成 31032。 -/
def detour (i : V) : Color :=
  if i = 0 ∨ i = 3 then (true,true) else if i = 4 then (true,false) else stage1 i

/-- 外圈从 31032 变成 31232，腾出颜色 0。 -/
def escaped (i : V) : Color :=
  if i = 2 then (true,false) else detour i

theorem detour_move :
    Kempe.switchAt E stage1 (true,false) (true,true) 0 = detour := by
  apply exact_move _ _ _ _ [4,3]
  all_goals decide

theorem finish_move :
    Kempe.switchAt E detour (false,false) (true,false) 2 = escaped := by
  apply exact_move _ _ _ _ []
  all_goals decide

theorem detour_proper : Kempe.Proper E detour := by
  rw [← detour_move,← first_move]
  exact Kempe.switchAt_proper (Kempe.switchAt_proper initial_proper _ _ _) _ _ _

theorem escape_filled :
    Kempe.Proper (Kempe.adjoin E rim) (Kempe.insertColor escaped (false,false)) := by
  refine Kempe.insert_iff.mpr ⟨?_,?_⟩
  · rw [← finish_move]
    exact Kempe.switchAt_proper detour_proper _ _ _
  · unfold Kempe.Missing
    decide

/-- 完整的三步证书。没有另选起点着色，也不声称三步在一切策略下最短。 -/
theorem escape_from_initial :
    Kempe.Proper (Kempe.adjoin E rim)
      (Kempe.insertColor
        (Kempe.switchAt E
          (Kempe.switchAt E
            (Kempe.switchAt E initial (false,false) (true,false) 0)
            (true,false) (true,true) 0)
          (false,false) (true,false) 2)
        (false,false)) := by
  rw [first_move,detour_move,finish_move]
  exact escape_filled

/-! ## 保持每个有名边界读数的第二条出路 -/

/-- 只交换 2、3 的另一个分量，五个边界读数仍为 21023。 -/
def insideSwap (i : V) : Color :=
  if i ∈ ([6,10,14,13,12] : List V) then
    Kempe.flip (true,false) (true,true) (stage1 i)
  else stage1 i

def insideExit (i : V) : Color :=
  if i = 2 then (true,true) else insideSwap i

theorem inside_move :
    Kempe.switchAt E stage1 (true,false) (true,true) 6 = insideSwap := by
  apply exact_move _ _ _ _ [10,14,13,12]
  all_goals decide

theorem inside_same (i : V) (hi : rim i) : insideSwap i = stage1 i := by
  have eq : ∀ j, rim j → insideSwap j = stage1 j := by decide
  exact eq i hi

theorem inside_changed : insideSwap 6 ≠ stage1 6 := by decide

theorem inside_proper : Kempe.Proper E insideSwap := by
  rw [← inside_move,← first_move]
  exact Kempe.switchAt_proper (Kempe.switchAt_proper initial_proper _ _ _) _ _ _

theorem inside_finish :
    Kempe.switchAt E insideSwap (false,false) (true,true) 2 = insideExit := by
  apply exact_move _ _ _ _ []
  all_goals decide

theorem inside_filled :
    Kempe.Proper (Kempe.adjoin E rim) (Kempe.insertColor insideExit (false,false)) := by
  refine Kempe.insert_iff.mpr ⟨?_,?_⟩
  · rw [← inside_finish]
    exact Kempe.switchAt_proper inside_proper _ _ _
  · unfold Kempe.Missing
    decide

/-- 两个中间状态在边界逐点相等。只改变内部，就能在下一步释放颜色 0。 -/
theorem inside_escape_from_initial :
    Kempe.Proper (Kempe.adjoin E rim)
      (Kempe.insertColor
        (Kempe.switchAt E
          (Kempe.switchAt E
            (Kempe.switchAt E initial (false,false) (true,false) 0)
            (true,false) (true,true) 6)
          (false,false) (true,true) 2)
        (false,false)) := by
  rw [first_move,inside_move,inside_finish]
  exact inside_filled

/-! ## 同一条后续命令区分当前有名边界相同的两份实现 -/

/-- 把下一条命令固定为从顶点 2 交换 0 和 3。 -/
noncomputable def probe (c : V → Color) := Kempe.switchAt E c (false,false) (true,true) 2

/-- 在 stage1 里，该分量通过 6 延伸到 4。名单中的重复访问用于走完支路。 -/
def beforeExit (i : V) : Color :=
  if i ∈ ([2,6,5,14,11,12,8,4] : List V) then
    Kempe.flip (false,false) (true,true) (stage1 i)
  else stage1 i

theorem probe_before : probe stage1 = beforeExit := by
  unfold probe
  apply exact_move _ _ _ _ [6,5,14,5,6,11,12,8,4]
  all_goals decide

theorem probe_after : probe insideSwap = insideExit := inside_finish

/-- 旧状态的外圈读数 21320 仍然用满四色。 -/
theorem before_full (k : Color) :
    ¬ Kempe.Proper (Kempe.adjoin E rim) (Kempe.insertColor (probe stage1) k) := by
  have hd : Kempe.Distinct beforeExit 0 1 2 4 := by constructor <;> decide
  rw [probe_before]
  intro ok
  have no := (Kempe.insert_iff.mp ok).2
  rcases hd.covers k with e | e | e | e
  · exact no 0 (by decide) e.symm
  · exact no 1 (by decide) e.symm
  · exact no 2 (by decide) e.symm
  · exact no 4 (by decide) e.symm

/-- 当前五点逐点同色，下一步后第 4 点读数分别为 0 与 3。
    旧状态不能直接补任何一色，另一状态可直接补 0。 -/
theorem same_action_separates :
    Kempe.Proper E stage1 ∧ Kempe.Proper E insideSwap ∧
    (∀ i, rim i → stage1 i = insideSwap i) ∧
    probe stage1 4 = (false,false) ∧ probe insideSwap 4 = (true,true) ∧
    (∀ k, ¬ Kempe.Proper (Kempe.adjoin E rim) (Kempe.insertColor (probe stage1) k)) ∧
    Kempe.Proper (Kempe.adjoin E rim) (Kempe.insertColor (probe insideSwap) (false,false)) := by
  refine ⟨?_,inside_proper,fun i hi => (inside_same i hi).symm,?_,?_,before_full,?_⟩
  · rw [← first_move]
    exact Kempe.switchAt_proper initial_proper _ _ _
  · rw [probe_before]
    rfl
  · rw [probe_after]
    rfl
  · rw [probe_after]
    exact inside_filled

def readRim (c : V → Color) (i : {j : V // rim j}) := c i.val

/-- 即使写死图和下一条命令，也没有只读当前五个有名颜色的确定更新函数。 -/
theorem no_rim_update :
    ¬ ∃ update : ({i : V // rim i} → Color) → ({i : V // rim i} → Color),
      ∀ c, Kempe.Proper E c → update (readRim c) = readRim (probe c) := by
  rintro ⟨update,step⟩
  obtain ⟨h₁,h₂,same,old,new,_⟩ := same_action_separates
  have eq : readRim stage1 = readRim insideSwap := funext (fun i => same i.val i.property)
  have after := (step _ h₁).symm.trans ((congrArg update eq).trans (step _ h₂))
  have impossible : (false,false) = (true,true) :=
    old.symm.trans ((congrFun after ⟨4,by decide⟩).trans new)
  contradiction

end Xinghan.Corona
