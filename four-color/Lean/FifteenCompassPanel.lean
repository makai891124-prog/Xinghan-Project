import FifteenCompassRepeat

/-!
16 顶点网的两个读数表。依次询问 AC、CB、BA，每次只挪一个点。甲的乘积为正，乙为负。换掉所有局部符号也不能让两份读数表一致。
-/
namespace Xinghan.Marked.Compass

open Exchange Exchange.Sixteen DASMobius

def first := readPair movieL
def other := readPair movieR

theorem fa : Alt first := alt_read _ _ _
theorem fb : Alt other := alt_read _ _ _

def model (z : Bool) (i j : Nat) :=
  if i=j then false else if i < 2 ∧ j < 2 then z else true

theorem model_alt (z : Bool) : Alt (model z) := by
  constructor
  · intro i; simp [model]
  intro i j; simp only [model,eq_comm,and_comm]

theorem show_all {w : Nat → Nat → Bool} {z : Bool} (q : ∀ i j, w i j = w j i)
    (m : code w = [true,true,true,true,true,z]) :
    ∀ i ∈ panel, ∀ j ∈ panel, readPair w i j = model z i j := by
  simp only [code,List.cons.injEq,and_true] at m
  have ca := (q 2 0).trans m.2.1
  have da := (q 3 0).trans m.2.2.1
  have cb := (q 2 1).trans m.2.2.2.1
  have db := (q 3 1).trans m.2.2.2.2.1
  have dc := (q 3 2).trans m.1
  have ba := (q 1 0).trans m.2.2.2.2.2
  simp [panel,readPair,model,ca,da,cb,db,dc,ba,
    m.1,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2.1,m.2.2.2.2.2]

theorem left_model : ∀ i ∈ panel, ∀ j ∈ panel, first i j = model false i j :=
  show_all (symm_light zero panel left) observations.1

theorem right_model : ∀ i ∈ panel, ∀ j ∈ panel, other i j = model true i j :=
  show_all (symm_light zero panel right) observations.2

def loop := tri 0 2 1

theorem in_loop : Inside panel loop := tri_in (by decide) (by decide) (by decide)

theorem opposite :
    holonomy (circuit (by decide : 0 < 3) loop first) = .pos ∧
    holonomy (circuit (by decide : 0 < 3) loop other) = .neg := by
  rw [loop,tiny,tiny,turn,turn]
  rw [left_model 0 (by decide) 2 (by decide),left_model 2 (by decide) 1 (by decide),
    left_model 1 (by decide) 0 (by decide),right_model 0 (by decide) 2 (by decide),
    right_model 2 (by decide) 1 (by decide),right_model 1 (by decide) 0 (by decide)]
  exact ⟨rfl,rfl⟩

theorem distinct_tours : ¬ SameTours panel first other := by
  intro h
  have v := h _ (by decide : 0 < 3) loop in_loop
  rw [opposite.1,opposite.2] at v
  contradiction

theorem distinct_frames : ¬ Aligned panel first other := fun h => distinct_tours (all_tours h)

end Xinghan.Marked.Compass
