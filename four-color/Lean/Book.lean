import Corona

/-!
# 三层五边形补上外侧中心后的两页书嵌入

给出全部十七个顶点的一个圈序。两页的边表用圈序中的位置编号，
从 0 开始。每页只把较小位置写在前面。检查给定证书，无需搜索画法。
这里验证组合嵌入条件，未形式化从画法到禁子式表述的转换。
-/

namespace Xinghan.Book

open Xinghan.Corona (V E rim)

abbrev Position := Fin 17
abbrev Arc := Position × Position
abbrev Node := Option V

def order : List Node :=
  [none, some 0, some 1, some 2, some 3, some 8, some 7, some 6, some 5,
    some 10, some 11, some 12, some 15, some 13, some 14, some 9, some 4]

def slot (i : Position) : Node := order.get i

def rank : Node → Position
  | none => 0
  | some i => ([1,2,3,4,16,8,7,6,5,15,9,10,11,13,14,12] : List Position).get i

def upper : List Arc :=
  [(0,1),(0,16),(1,2),(1,8),(1,15),(1,16),(2,3),(2,7),(2,8),(3,4),
   (3,6),(3,7),(4,5),(4,6),(5,6),(6,7),(7,8),(8,9),(8,14),(8,15),
   (9,10),(9,12),(9,14),(10,11),(10,12),(11,12),(12,13),(12,14),
   (13,14),(14,15),(15,16)]

def lower : List Arc :=
  [(0,2),(0,3),(0,4),(4,16),(5,11),(5,13),(5,15),(5,16),
   (6,10),(6,11),(7,9),(7,10),(11,13),(13,15)]

def Listed (i j : Position) : Prop :=
  (i,j) ∈ upper ∨ (j,i) ∈ upper ∨ (i,j) ∈ lower ∨ (j,i) ∈ lower

/-- 严格交替才算相交，共端点不算。量词包含两条弧的两种先后次序。 -/
def Noncrossing (page : List Arc) : Prop :=
  (∀ a ∈ page, a.1 < a.2) ∧
  ∀ a ∈ page, ∀ b ∈ page, ¬ (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2)

local instance : DecidableRel (Kempe.adjoin E rim) := by
  intro a b
  cases a <;> cases b <;> unfold Kempe.adjoin <;> infer_instance

local instance : DecidableRel Listed := by
  intro i j
  unfold Listed
  infer_instance

theorem rank_slot : ∀ i : Position, rank (slot i) = i := by decide

theorem slot_rank (x : Node) : slot (rank x) = x := by
  cases x with
  | none => rfl
  | some v =>
    have h : ∀ i : V, slot (rank (some i)) = some i := by decide
    exact h v

theorem separate : Function.Injective slot :=
  fun {i j} h => (rank_slot i).symm.trans ((congrArg rank h).trans (rank_slot j))

theorem covers (x : Node) : ∃ i, slot i = x := ⟨rank x,slot_rank x⟩

theorem hamiltonian : ∀ i : Position, Kempe.adjoin E rim (slot i) (slot (i+1)) := by
  decide

theorem all_edges : ∀ i j : Position, Kempe.adjoin E rim (slot i) (slot j) ↔ Listed i j := by
  decide

theorem unique_edges : (upper ++ lower).Nodup := by decide

theorem upper_clear : Noncrossing upper := by
  unfold Noncrossing
  decide

theorem lower_clear : Noncrossing lower := by
  unfold Noncrossing
  decide

/-- 每一条原图边恰有一页容纳它，同页弧端点不交替。 -/
theorem certificate :
    Function.Injective slot ∧ (∀ x, ∃ i, slot i = x) ∧
    (∀ i : Position, Kempe.adjoin E rim (slot i) (slot (i+1))) ∧
    (∀ i j : Position, Kempe.adjoin E rim (slot i) (slot j) ↔ Listed i j) ∧
    (upper ++ lower).Nodup ∧ (upper ++ lower).length = 45 ∧
    Noncrossing upper ∧ Noncrossing lower :=
  ⟨separate,covers,hamiltonian,all_edges,unique_edges,rfl,upper_clear,lower_clear⟩

end Xinghan.Book
