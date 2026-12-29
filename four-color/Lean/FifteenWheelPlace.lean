import FifteenWheelGraph

/-!
真实放点和代数次数的第一步核对。每个地址都出现在棱柱上，上下两圈可独立分配，次数核对保留重数。
-/
namespace Xinghan.Marked.Wheel

variable {α : Type}
open Edge

def rails (s : List α) (t b : α → Nat) :=
  s.flatMap fun i => List.replicate (t i) (top i) ++ List.replicate (b i) (base i)

def crosses (p : List (α × α)) (r : α → Nat) :=
  p.flatMap fun z => List.replicate (r z.1) (rung z.1 z.2)

def marks (x a : α) (s : List α) (t b r : α → Nat) :=
  rails (x::s) t b ++ crosses (tour x a s) r

theorem located {x a : α} {s : List α} (t b r : α → Nat) :
    AtEdge.live (prism x a s) (marks x a s t b r) := by
  intro v m
  rcases List.mem_append.mp m with u|u
  · obtain ⟨i,l,z⟩ := List.mem_flatMap.mp u
    obtain ⟨⟨j,k⟩,w,h⟩ := at_rail (a:=a) l
    change k=i at h
    subst i
    rcases List.mem_append.mp z with z|z <;> obtain ⟨_,rfl⟩ := List.mem_replicate.mp z
    · exact ⟨(top j,rung j k,top k),List.mem_flatMap.mpr ⟨(j,k),w,List.mem_cons_self⟩,
        Or.inr (Or.inr rfl)⟩
    exact ⟨(base k,rung j k,base j),List.mem_flatMap.mpr ⟨(j,k),w,by simp [cell]⟩,Or.inl rfl⟩
  obtain ⟨⟨i,j⟩,l,z⟩ := List.mem_flatMap.mp u
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp z
  exact ⟨(top i,rung i j,top j),List.mem_flatMap.mpr ⟨(i,j),l,List.mem_cons_self⟩,
    Or.inr (Or.inl rfl)⟩

def loaded (p : List (α × α)) (r : α → Nat) :=
  p.flatMap fun z => List.replicate (r z.1+1) [z.1,z.2]

theorem loaded_path (s : List α) (r : α → Nat) : loaded (along s) r=rungs r s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    cases s with
    | nil => rfl
    | cons y s =>
      change List.replicate (r x+1) [x,y]++loaded (along (y::s)) r=_
      rw [ih];rfl

theorem loaded_tour (x a : α) (s : List α) (r : α → Nat) :
    loaded (tour x a s) r=allRows r x a s := by
  change List.replicate (r a+1) [a,x]++loaded (along (x::s)) r=_
  rw [loaded_path];rfl

theorem count_rungs (p : List (α × α)) (r : α → Nat) :
    (loaded p r).length=p.length+(crosses p r).length := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    simp [loaded,crosses] at *;omega

theorem count_rails (s : List α) (t b : α → Nat) :
    (rails s t b).length=timesUsed s (fun i => t i+b i) := by
  induction s <;> simp_all [rails,timesUsed,Nat.add_assoc]

theorem count_marks {x a : α} {s : List α} (e : (x::s).getLast?=some a) (t b r : α → Nat) :
    (marks x a s t b r).length=timesUsed (x::s) (fun i => t i+b i)+timesUsed (x::s) r := by
  rw [marks,List.length_append,count_rails]
  have p := count_rungs (tour x a s) r
  have q := congrArg List.length (tour_second x a s)
  rw [loaded_tour,rows_length e] at p
  rw [List.length_map] at q
  omega

end Xinghan.Marked.Wheel
