import FifteenFrameLoop

/-!
两份小问卷，每份含中心问题、任一位置的局部问题和一位方向信息。检验的是 8 个固定方向和单独一位的读数，不涉及长链上全部词。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

abbrev Static := Core × Core
abbrev Probe := Core × Bool

def joints (c : Bool) : List Static :=
  if c then [(14,25),(15,25),(15,26)] else [(14,25),(15,25)]
def bars (c : Bool) : List Probe :=
  if c then [(29,true),(30,false),(31,false),(33,true),(35,false)]
  else [(29,true),(30,false),(35,false)]

def headQ (n : Nat) (c : Bool) :=
  (joints c).map (fun (a,b) => fixed n a b)
def cell (c : Bool) (i : Fin n) :=
  (bars c).map (fun (k,r) => column n k i r)
def strip (n : Nat) (c : Bool) := (List.finRange n).flatMap (cell c)

def sumCost {A : Type} (x y : A → Bool) : List A → Nat
  | [] => 0
  | a::r => cost (x a) (y a)+sumCost x y r

def atHead (f : Face) (p : Static) := grid f p.1 p.2
def atCell (f : Face) (x : Bool) (p : Probe) := signs f p.1 (x ^^ p.2)
def rootCost (c : Bool) (f g : Face) := sumCost (atHead f) (atHead g) (joints c)
def bitCost (c : Bool) (f g : Face) (x y : Bool) :=
  sumCost (atCell f x) (atCell g y) (bars c)

theorem head_cost (c : Bool) (f g : Face) (x y : Word n) :
    dist (f,x) (g,y) (headQ n c)=rootCost c f g := by cases c <;> rfl

theorem cell_cost (c : Bool) (f g : Face) (x y : Word n) (i : Fin n) :
    dist (f,x) (g,y) (cell c i)=bitCost c f g (x i) (y i) := by
  cases c <;> simp [cell,bars,dist,entry,bitCost,sumCost,atCell]

theorem local_bound (c : Bool) (f : Face) (x y : Bool) (p : parity f=false) (v : x≠y) :
    level c ≤ bitCost c f f x y := by
  revert p v c f x y
  decide

theorem strip_bound (c : Bool) (f g : Face) (x y : Word n) (i : Fin n) :
    bitCost c f g (x i) (y i)≤dist (f,x) (g,y) (strip n c) := by
  obtain ⟨s,t,h⟩ := List.mem_iff_append.mp (List.mem_finRange i)
  rw [strip,h,List.flatMap_append,List.flatMap_cons,dist_add,dist_add,cell_cost]
  omega

set_option maxHeartbeats 2000000 in
theorem code_bound (c : Bool) (f g : Face) (x y : Bool) (h : f≠g) :
    level c ≤ rootCost c f g + bitCost c f g x y + cost (tag c f) (tag c g) := by
  revert h c f g x y
  decide

end Xinghan.Marked.Contact.Span.Echo.Compass
