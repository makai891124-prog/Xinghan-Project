import FifteenReachJoin

/-!
三角接缝的最短路计算。矩阵来自两个端块和单个五棱柱的面邻接。每加三段距离多二，固定左边 18、右边在 22 与 26 中选择就能达到。
-/
namespace Xinghan.Marked.Contact.Span.Reach
open Q
variable {n : Nat}

/-- Dual distances to the three vertices opposite the arms. -/
abbrev Three := Nat × Nat × Nat
def least (x y z : Nat) := min x (min y z)

def shift (d : Three) (k : Nat) : Three := (d.1+k,d.2.1+k,d.2.2+k)

def last (d v : Three) :=
  least (d.1+v.1) (d.2.1+v.2.1) (d.2.2+v.2.2)

def move (d : Three) : Three :=
  (last d (1,1,2),last d (1,2,1),last d (0,1,1))

def start : Three := (1,2,1)
def route : Nat → Three
  | 0 => start
  | m+1 => move (route m)

def finish (d : Three) := last d (1,1,2) + 1
def hops (n : Nat) := finish (route n)

theorem shift_last (d v : Three) (k) :
    last (shift d k) v=last d v+k := by
  simp only [last,least,shift]
  omega

theorem shift_move (d : Three) (k) : move (shift d k)=shift (move d) k := by
  simp [move,shift_last]
  rfl

theorem shift_route (m : Nat) : route (m+1+3)=shift (route (m+1)) 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show m+1+1+3=m+1+3+1 by omega,route,ih,shift_move]
    rfl

theorem period (m : Nat) : hops (m+3)=hops m+2 := by
  cases m with
  | zero => rfl
  | succ m =>
    unfold hops finish
    rw [shift_route,shift_last]

theorem exact_hops (m : Nat) : hops m = 3+(2*m+1)/3 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 | 1 | 2 => rfl
    | m+3 => rw [period,ih m (by omega)];omega

theorem too_far (m : Nat) : m<hops (3*m) := by rw [exact_hops];omega

def to22 (m : Nat) := last (route m) (1,2,2)+1
def to26 (m : Nat) := last (route m) (2,1,2)+1

theorem nearest (m) : min (to22 m) (to26 m) = hops m := by
  simp only [to22,to26,hops,finish,last,least]
  omega

def chosen (m : Nat) : TailEdge := if to22 m≤to26 m then 22 else 26

theorem choose_right (k : EndFilm) (p : lit k=true) (m : Nat) :
    measure k (.fromL 18) (.fromR (chosen m))=1 ∧
    (if to22 m≤to26 m then to22 m else to26 m)=hops m := by
  have y := lights k p
  have t := nearest m
  unfold chosen
  split
  · exact ⟨y.1,by omega⟩
  exact ⟨y.2,by omega⟩

end Xinghan.Marked.Contact.Span.Reach
