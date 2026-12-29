import FifteenListenDecision

/-!
删去立方体一个顶点，露出 0、1、2 三根线。三个相邻选择各可翻转，任意两个同时翻转都在一处顶点冲突。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}

def ports : Star Nat := (0,1,2)
def web : List (Star Nat) :=
  [(0,3,5),(3,4,6),(4,1,7),(2,8,11),(5,8,9),(6,9,10),(7,10,11)]

def inner : List Nat := [3,4,5,6,7,8,9,10,11]

theorem concrete : Patch inner web ports := by
  constructor
  · decide
  apply List.perm_iff_count.mpr
  intro e
  simp only [web,edges,ports,legs,inner,List.count_append,List.count_cons,List.count_nil]
  omega

def paint3 (i j k : P) : Nat → P
  | 3 => i
  | 4 => j
  | 5 => -i
  | 6 => -(i+j)
  | 7 => .b + -j
  | 8 => k
  | 9 => i + -k
  | 10 => j+k
  | 11 => .a + -k
  | _ => .z

def reference (c : Nat → P) := mix inner c (seed ports)
def fits3 (c : Nat → P) := Proper web (reference c)

def Four (i j k : P) :=
  (i=.a ∧ j=.z ∧ k=.z) ∨ (i=.b ∧ j=.z ∧ k=.z) ∨
  (i=.a ∧ j=.b ∧ k=.z) ∨ (i=.a ∧ j=.z ∧ k=.a)

theorem remaining {i j k : P} (a : distinct i j k) : k=-(i+j) := by
  have b := ((split_iff _ _ _).mp a).1
  revert b; cases i <;> cases j <;> cases k <;> decide

theorem upper (p : fits3 c) : c 3≠.z ∧ c 4≠.a ∧ c 8≠.b ∧
    c 5 = -c 3 ∧ c 7 = .b + -c 4 ∧ c 11 = .a + -c 8 := by
  have x := p (0,3,5) (by simp [web])
  have y := p (4,1,7) (by simp [web])
  have t := p (2,8,11) (by simp [web])
  change exp .z + exp (c 3) + exp (c 5) = 0 at x
  change exp (c 4) + exp .a + exp (c 7) = 0 at y
  change exp .b + exp (c 8) + exp (c 11) = 0 at t
  rw [sum_zero_iff] at x y t
  refine ⟨Ne.symm x.1,y.1,Ne.symm t.1,remaining x,?_,?_⟩
  · rw [remaining y,invp,addp]; rfl
  rw [remaining t,invp]; rfl

theorem decide_side
    (a : i≠.z) (b : j≠.a) (c : k≠.b) (x : i≠j) (y : -i≠k) (u : P.b+ -j≠P.a+ -k) :
    Four i j k := by
  have clash₁ : i=.b → j≠.b := fun h e => x (h.trans e.symm)
  have clash₂ : i=.b → k≠.a := by
    rintro rfl rfl; exact y rfl
  have clash₃ : j=.b → k≠.a := by
    rintro rfl rfl; exact u rfl
  by_cases r : i=.b
  · exact .inr (.inl ⟨r,by cases j <;> grind,by cases k <;> grind⟩)
  have w : i=.a := by cases i <;> grind
  by_cases s : j=.b
  · exact .inr (.inr (.inl ⟨w,s,by cases k <;> grind⟩))
  have l : j=.z := by cases j <;> grind
  cases k <;> simp [Four,w,l] at *

end Xinghan.Marked.Listen
