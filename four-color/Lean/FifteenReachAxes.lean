import FifteenReachSum

/-!
无需输入着色。对左侧四个、右侧六个坐标由域求和直接推出真实边的全部一阶读数。两个不同的左端只有与右端联合取迹后才相等。
-/
namespace Xinghan.Marked.Contact.Span.Reach
open Q
variable {n : Nat}

open EndFilm

def valuesL : EndFilm → List Q
  | D => [0,0,0,exp .a]
  | C => [0,0,0,exp .b]
  | S => [0,0,1,exp .b]

def valuesR : List Q := [0,0,0,0,0,exp .a]

theorem baseL (k : EndFilm) : axisL (wl k)=valuesL k := by cases k <;> rfl
theorem baseR : axisR wr=valuesR := by rfl

theorem no_left (k : EndFilm) : sum2 (wl k) (fun _ _ => 1)=0 := by
  have k' := congrArg (fun l => l[0]?.getD 0) (baseL k)
  cases k <;> exact k'

theorem no_right : sum4 wr (fun _ _ _ _ => 1)=0 :=
  by rfl

def L (k : EndFilm) (i : Core) := form (valuesL k) (lmask k i)
def R (j : TailEdge) := form valuesR (rmask j)

theorem singleL (k : EndFilm) (i : Core) :
    sum2 (wl k) (fun x y => atLeft k x y i)=L k i := by
  unfold atLeft L
  rw [combineL,baseL]

theorem singleR (j : TailEdge) :
    sum4 wr (fun u v z r => atRight u v z r j)=R j := by
  unfold atRight R
  rw [combineR,baseR]

def zoneL (i : Core) :=
  [18,19,21,22,24,25,26,27,30,32,34,35].contains i.val
def zoneR (j : TailEdge) :=
  [22,24,25,26,28,32,33,34,36,37].contains j.val

theorem reach_left (i : Core) :
    (L D i=0 ∨ L D i=exp .a) ∧
    (echo (L C i * exp .b)=if zoneL i then 1 else 0) ∧
    (echo (L S i * exp .b)=if zoneL i then 1 else 0) := by
  revert i
  decide

theorem reach_right (j : TailEdge) :
    R j = if zoneR j then exp .a else 0 := by
  revert j
  decide

end Xinghan.Marked.Contact.Span.Reach
