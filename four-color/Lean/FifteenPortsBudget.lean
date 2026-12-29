import FifteenPortsHalf

/-!
补足到三的倍数只需再借用一次已选顶点，点数为一或二。对 n 个顶点的非空连通三价网，给出无需输入着色的三倍上取整预算程序。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

def pad (A : List (Star E)) : List (Pair E) :=
  match A with
  | [] => []
  | v::_ =>
    let l := ports A
    if glue l=.z then l else door v (-(glue l)) :: l

theorem pad_ok (t : A⊆f) : ok f (pad A) := by
  cases A with
  | nil => simp [pad,ok]
  | cons v A =>
    rw [pad]
    dsimp only
    split
    · exact ports_ok t
    next k =>
      intro g m
      rcases List.mem_cons.mp m with rfl|u
      · have r : ∀ j : P,j≠.z → -j≠.z := by intro j; cases j <;> decide
        exact door_ok (t List.mem_cons_self) (r _ k)
      · exact ports_ok t _ u

theorem pad_has (A : List (Star E)) : ports A ⊆ pad A := by
  cases A with
  | nil => exact List.Subset.refl _
  | cons v A =>
    rw [pad]
    dsimp only
    split
    · exact List.Subset.refl _
    · exact fun _ h => List.mem_cons_of_mem _ h

theorem pad_zero (A : List (Star E)) : glue (pad A)=.z := by
  cases A with
  | nil => rfl
  | cons v A =>
    rw [pad]
    dsimp only
    split
    · assumption
    · rw [glue,door,np]

theorem port_price (A : List (Star E)) : price (ports A)=A.length := by
  induction A with
  | nil => rfl
  | cons v A ih =>
    change 1+price (ports A)=A.length+1
    rw [ih,Nat.add_comm]

theorem pad_price (A : List (Star E)) : price (pad A)=3*((A.length+2)/3) := by
  have k : price (pad A)%3=0 := by rw [mod_price,pad_zero]; rfl
  suffices A.length≤price (pad A) ∧ price (pad A)≤A.length+2 by omega
  clear k
  cases A with
  | nil => simp [pad,price]
  | cons v A =>
    rw [pad]
    dsimp only
    split
    · rw [port_price]; omega
    · rw [price,port_price,door]
      have w := dot_bound (-(glue (ports (v::A))))
      dsimp only
      omega

theorem separating_more (u : Separates f l) (w : l⊆r) : Separates f r :=
  fun x p y q h => u x p y q (fun g m => h g (w m))

variable [DecidableEq E]

def plan (f : List (Star E)) := pad (listens f)

def draw (f : List (Star E)) := pick f (plan f)

theorem draw_rule (a : e∈edges f) (c : Joined f) :
    (check f (draw f)=1 ↔ ∃ x,Proper f x) ∧
    mass (names f) (draw f)≤3*(((listens f).length+2)/3) := by
  rw [← pad_price]
  exact solves a (pad_ok (seen f)) (pad_zero _)
    (separating_more (listens_separate a c) (pad_has _))

theorem half_price (p : Paired f) (c : Joined f) (a : e∈edges f) :
    (score f (draw f)=1 ↔ ∃ x,Proper f x) ∧
    mass (names f) (draw f)≤3*((f.length+5)/6) := by
  obtain ⟨h,w⟩ := draw_rule a c
  rw [check_eq] at h
  have k := width p c a
  exact ⟨h,by omega⟩

theorem dark_result (a : e∈edges f) (c : Joined f) :
    check f (draw f)=0 ↔ ¬∃ x,Proper f x := by
  rw [← (draw_rule a c).1,check_eq]
  constructor
  · intro t h; exact one_nz (h ▸ t)
  · intro u; exact Classical.byContradiction (fun t => u (unit t))

end Xinghan.Marked.Ports
