import FifteenRibbonSigns

/-!
选一个代表就知道整条交替路。这里的传播还允许两份完整合法记录的中心值相同却不全为一。
-/
namespace Xinghan.Marked.Ribbon

open Q Needle Compass

variable {E : Type} {fs : List (Star E)} {M L T s : List E}
variable {x y z u v : E} {b c d : E → P}
variable [DecidableEq E]

omit [DecidableEq E] in
theorem agree_step (p : Proper fs b) (q : Proper fs c)
    (a : ∀ z ∈ M, b z=c z) (n : Next fs M x y) (t : b x=c x) : b y=c y := by
  obtain ⟨z,i,_,h⟩ := at_next p n
  rcases h with e|e
  · exact (force_pair (at_round p e) (at_round q e) (a _ i)).mp t
  exact (force_pair (at_round p e) (at_round q e) (a _ i)).mpr t

theorem propagate (p : Proper fs b) (q : Proper fs c)
    (a : ∀ z ∈ M, b z=c z) (h : Group fs M x y) (t : b x=c x) : b y=c y := by
  obtain ⟨_,u⟩ := h
  induction u with
  | stay => exact t
  | next _ n ih => exact agree_step p q a n ih

def Spans (fs : List (Star E)) (M L : List E) :=
  ∀ y, Active fs M y → ∃ x ∈ L, Group fs M x y

def Clean (fs : List (Star E)) (M L : List E) :=
  ∀ x ∈ L, Active fs M x

def Different (fs : List (Star E)) (M L : List E) :=
  ∀ x ∈ L, ∀ y ∈ L, Group fs M x y → x=y

structure Roots (fs : List (Star E)) (M L : List E) : Prop where
  actual : Clean fs M L
  apart : Different fs M L
  simple : L.Nodup
  full : Spans fs M L

theorem pins (a : Spans fs M L) : Pins fs (L++M) := by
  intro b c p q t y hy
  have z : ∀ y ∈ M, b y=c y := fun y k => t _ (List.mem_append_right _ k)
  by_cases f : y∈M
  · exact z y f
  obtain ⟨x,i,g⟩ := a y ⟨(mem_dedup _ _).mpr hy,f⟩
  exact propagate p q z g (t _ (List.mem_append_left _ i))

theorem support (m : Matching fs M) (a : Clean fs M L) :
    ∀ y ∈ L++M, y ∈ names fs := by
  intro y h
  rcases List.mem_append.mp h with x|x
  · exact (a y x).1
  exact m.1 y x

theorem component_agree (p : Realizes fs M b) (q : Realizes fs M c)
    (n : Group fs M x y) (t : b x=c x) : b y=c y :=
  propagate p.1 q.1 (fun i h => (p.2 i h).trans (q.2 i h).symm) n t

end Xinghan.Marked.Ribbon
