import FourteenAxisBudgetBound

/-! 把两轴倾斜四十五度，交错扫过一列点，每次都能用足两个分界。 -/

namespace Xinghan.Joint.AxisBudget

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point)
open GridWindow (Camera axes)
open OriginPlane (pull scale add)
variable {a b p q : Point} {c : Camera} {x₀ y₀ r t m n : Int}
  {F : List Camera} {N k i j : Nat}

def sweep (k : Nat) : Camera :=
  ((1,-1),4*(k:Int)+1,4*(k:Int)+3)

def tape (N : Nat) := (List.range N).map sweep
def row (i : Nat) : Point := ((i:Int),0)

theorem clear (k : Nat) : GridWindow.clear (sweep k) := by
  intro q
  simp only [GridWindow.axes,scale,sweep]
  omega

theorem step_read (k i : Nat) :
    read (sweep k) (row i) =
    (decide (4*(k:Int)+1 ≤ 2*(i:Int)),decide (4*(k:Int)+3 ≤ 2*(i:Int))) := by
  simp [read,row,GridWindow.axes,scale,sweep,pull]

theorem separates (a : i < j) :
    read (sweep (i/2)) (row i) ≠ read (sweep (i/2)) (row j) := by
  rw [step_read,step_read]
  intro h
  have e := congrArg Prod.fst h
  have f := congrArg Prod.snd h
  simp only [decide_eq_decide] at e f
  omega

theorem row_site (i : Nat) : site (0,0) (1,0) (i:Int) = row i := by
  simp [site,add,scale,row]

theorem sharp (N : Nat) :
    (tape N).length = N ∧ (∀ c, c ∈ tape N → GridWindow.clear c) ∧
    resolves (tape N) (0,0) (1,0) (fun j => (j:Int)) (2*N) := by
  refine ⟨by simp [tape],?_,?_⟩
  · intro c h
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact clear k
  intro i j e h
  simp only [row_site]
  exact witness (List.mem_map_of_mem (f := sweep) (List.mem_range.mpr (by omega))) (separates e)

theorem optimal (N k : Nat) :
    (∃ F : List Camera, F.length = N ∧
      resolves F (0,0) (1,0) (fun i => (i:Int)) k) ↔ k ≤ 2*N := by
  constructor
  · rintro ⟨F,w,h⟩
    have t := ceiling (fun i _ => by omega) h
    omega
  intro h
  exact ⟨_,(sharp N).1,fun i j u v => (sharp N).2.2 i j u (Nat.le_trans v h)⟩

end Xinghan.Joint.AxisBudget
