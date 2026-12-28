import FourteenMovingOriginChart

/-! 沿边的三种位置和四种转向精确对应全部异号有序对。只检验局部坐标代数。 -/

namespace Xinghan.Joint.MovingOrigin

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}

def place (a b : Color) : Place :=
  if b = cw a then .minus else if b = across a then .middle else .plus

def choose (a b : Color) : Chart := ⟨place a b,a⟩

theorem different (j : Place) (a : Color) : a ≠ mate j a := by
  obtain ⟨a,b⟩ := a
  cases j <;> cases a <;> cases b <;> simp [mate,cw,across,ccw]

theorem positions (a : Color) (j : Place) : place a (mate j a) = j := by
  obtain ⟨a,b⟩ := a
  cases j <;> cases a <;> cases b <;> simp [place,mate,cw,across,ccw]

theorem realize (h : α ≠ β) : mate (place α β) α = β := by
  obtain ⟨a,b⟩ := α
  obtain ⟨e,f⟩ := β
  cases a <;> cases b <;> cases e <;> cases f <;>
    simp_all [place,mate,cw,across,ccw]

theorem forward (h : α ≠ β) : pair (choose α β) = (α,β) :=
  Prod.ext rfl (realize h)

theorem back (c : Chart) : choose (pair c).1 (pair c).2 = c := by
  cases c
  simp [pair,choose,positions]

theorem one_to_one (c c' : Chart) (e : pair c = pair c') : c = c' := by
  calc
    c = choose (pair c).1 (pair c).2 := (back c).symm
    _ = choose (pair c').1 (pair c').2 := by rw [e]
    _ = c' := back c'

theorem rule (u : upper d p) (v : lower d q) :
    report d c p ≠ report d c q := by
  rw [top c u,bottom c v]
  exact different _ _

theorem exact_chart (t : 0 < d) (h : α ≠ β) :
    ∃ c : Chart, (∃ p q, upper d p ∧ lower d q) ∧
      (∀ p q, upper d p → lower d q →
      (report d c p,report d c q) = (α,β)) ∧
      ∀ c' p q, upper d p → lower d q → (report d c' p,report d c' q) = (α,β) → c' = c := by
  refine ⟨choose α β,⟨_,_,available t⟩,fun _ _ a b => (whole _ a b).trans (forward h),?_⟩
  intro c' p q a b e
  exact one_to_one _ _ (((whole _ a b).symm.trans e).trans (forward h).symm)

def reverse (c : Chart) := choose (pair c).2 (pair c).1

theorem reversed (c : Chart) : pair (reverse c) = ((pair c).2,(pair c).1) :=
  forward (different _ _).symm

theorem double (c : Chart) : reverse (reverse c) = c := by
  apply one_to_one
  rw [reversed,reversed]

end Xinghan.Joint.MovingOrigin
