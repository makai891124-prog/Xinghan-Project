import FifteenListenRow

/-!
十二根线的单点题只给五条独立信息。沿三个端口及相邻顶点逐次传递，得到其余七条线的答案。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}
variable {x y : State}
open DASFoundations

def start := [wire 0,wire 1,wire 3,wire 4,wire 8]

theorem from_five {v w : Vec} (h : ∀ t ∈ start, ray v t=ray w t) :
    ∀ i ∈ allWires, ray v (wire i)=ray w (wire i) := by
  let same (i : Nat) := ray v (wire i)=ray w (wire i)
  have hop {x y : Nat} (a : same x) (b : same y) (k : Nat)
      (e : bulb (wire k)=link (bulb (wire x)) (bulb (wire y))) : same k := by
    unfold same at *
    rw [alternate v e,alternate w e,a,b]
  have u0 : same 0 := h _ (by simp [start])
  have u1 : same 1 := h _ (by simp [start])
  have u3 : same 3 := h _ (by simp [start])
  have u4 : same 4 := h _ (by simp [start])
  have u8 : same 8 := h _ (by simp [start])
  have u2 := hop u0 u1 2 rfl
  have u5 := hop u0 u3 5 rfl
  have u6 := hop u3 u4 6 rfl
  have u7 := hop u1 u4 7 rfl
  have u9 := hop u5 u8 9 rfl
  have u10 := hop u6 u9 10 rfl
  have u11 := hop u2 u8 11 rfl
  change ∀ i ∈ allWires, same i
  simp [allWires,inner,u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11]

def cheap (v w : Vec) (n : Nat) :=
  ∀ t : Probe, fee t=n → ray v t=ray w t

theorem free {v w : Vec} (h : ray v (stick bare)=ray w (stick bare)) : cheap v w 0 := by
  intro t k
  rw [fee_as_mass] at k
  have s : ∀ e ∈ allWires, assign t e=bare e := zeros k
  rw [from_sheet s v,from_sheet s w,h]

theorem unit {v w : Vec} (h : ∀ t ∈ start, ray v t=ray w t) : cheap v w 1 := by
  intro t k
  rw [fee_as_mass] at k
  obtain ⟨i,m,s⟩ := single (by decide) k
  rw [from_sheet s v,from_sheet s w]
  exact from_five h i m

end Xinghan.Marked.Listen
