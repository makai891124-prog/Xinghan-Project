import FifteenWheelTotals

/-!
用同一套边名写出上下两圈的三岔口。两个实体位置可以共用一个盘变量。
-/
namespace Xinghan.Marked.Wheel

variable {α : Type}

inductive Edge (α : Type) where
  | top (i : α)
  | base (i : α)
  | rung (i j : α)
  deriving DecidableEq

open Edge

def tag : Edge α → List α
  | top i | base i => [i]
  | rung i j => [i,j]

def cell (p : α × α) : List (Star (Edge α)) :=
  [(top p.1,rung p.1 p.2,top p.2),(base p.2,rung p.1 p.2,base p.1)]

def along : List α → List (α × α)
  | x::y::s => (x,y)::along (y::s)
  | _ => []

def tour (x a : α) (s : List α) := (a,x) :: along (x::s)
def prism (x a : α) (s : List α) := (tour x a s).flatMap cell

def forms (p : List (α × α)) := p.map fun z => [z.1,z.2]

theorem path_forms (s : List α) : forms (along s)=links s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    cases s with
    | nil => rfl
    | cons y s =>
      change [x,y]::forms (along (y::s))=_
      rw [ih];rfl

theorem tour_forms (x a : α) (s : List α) : forms (tour x a s)=rim x a s := by
  change [a,x]::forms (along (x::s))=_
  rw [path_forms];rfl

theorem tour_second (x a : α) (s : List α) : (tour x a s).map Prod.snd=x::s := by
  induction s generalizing x a with
  | nil => rfl
  | cons y s ih =>
    change x::(tour y x s).map Prod.snd=_
    rw [ih]

theorem vertices (x a : α) (s : List α) :
    (prism x a s).length=2*(x::s).length := by
  induction s generalizing x a with
  | nil => rfl
  | cons y s ih =>
    change ((cell (a,x))++prism y x s).length=_
    rw [List.length_append,ih,show (cell (a,x)).length=2 by rfl]
    simp only [List.length_cons];omega

theorem at_rail {x a i : α} {s : List α} (m : i∈x::s) :
    ∃ p∈tour x a s, p.2=i := by
  rw [←tour_second x a s] at m
  exact List.mem_map.mp m

variable [DecidableEq α]

theorem check_prism (x a : α) (s : List α) :
    fits (prism x a s) tag (rim x a s)=true := by
  rw [fits,List.all_eq_true]
  intro v m
  obtain ⟨⟨u,w⟩,t,b⟩ := List.mem_flatMap.mp m
  have f : [u,w]∈rim x a s := by
    rw [← tour_forms]
    exact List.mem_map.mpr ⟨(u,w),t,rfl⟩
  simp [cell] at b
  rcases b with rfl|rfl
  · simp [usable,tag,f,cancelSeeds,toggleSeed]
  by_cases z : u=w
  · subst w; simp [usable,tag,f,cancelSeeds,toggleSeed]
  simp [usable,tag,f,cancelSeeds,toggleSeed,z,Ne.symm z]

end Xinghan.Marked.Wheel
