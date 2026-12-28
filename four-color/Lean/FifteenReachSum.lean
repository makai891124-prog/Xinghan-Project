import FifteenReachCancel

/-!
线性性让每一端只需计算少数个坐标的带权和。权可以任意给定。对称双份封口的未标记权是单侧所有因子的积。
-/
namespace Xinghan.Marked.Contact.Span.Reach
open Q
variable {n : Nat}

open EndFilm

def product : List Q → Q
  | [] => 1
  | x::t => x*product t

def wl (k : EndFilm) (x y : Q) := product (lf k x y)
def wr (u v z r : Q) := product (rf u v z r)
abbrev F2 := Q → Q → Q
abbrev F4 := Q → Q → Q → Q → Q

def sum2 (w g : F2) :=
  fieldSum fun x => fieldSum fun y => w x y * g x y

def sum4 (w g : F4) :=
  fieldSum fun u => fieldSum fun v => sum2 (w u v) (g u v)

theorem plus2 (w x y : F2) :
    sum2 w (fun a b => x a b+y a b)=sum2 w x+sum2 w y := by
  simp only [sum2,splash,field_add]

theorem plus4 (w x y : F4) :
    sum4 w (fun a b c d => x a b c d+y a b c d)=sum4 w x+sum4 w y := by
  simp only [sum4,sum2,splash,field_add]

theorem bit2 (w g : F2) (a k : Nat) :
    sum2 w (fun x y => col a (g x y) k)=col a (sum2 w g) k := by
  unfold col
  cases k.testBit a <;> simp [sum2,fieldSum]

theorem bit4 (w g : F4) (a k : Nat) :
    sum4 w (fun u v z r => col a (g u v z r) k)=col a (sum4 w g) k := by
  unfold col
  cases k.testBit a <;> simp [sum4,sum2,fieldSum]

def axisL (w : F2) := [sum2 w (fun _ _ => 1),sum2 w (fun _ _ => exp .a),
  sum2 w (fun x _ => x),sum2 w (fun _ y => y)]

def axisR (w : F4) := [sum4 w (fun _ _ _ _ => 1),sum4 w (fun _ _ _ _ => exp .a),
  sum4 w (fun u _ _ _ => u),sum4 w (fun _ v _ _ => v),
  sum4 w (fun _ _ z _ => z),sum4 w (fun _ _ _ r => r)]

theorem combineL (w : F2) (i : Nat) :
    sum2 w (fun x y => form (left x y) i)=form (axisL w) i := by
  simp only [read_left,zero_add,plus2]
  rw [bit2 w (fun _ _ => 1),bit2 w (fun _ _ => exp .a),
    bit2 w (fun x _ => x),bit2 w (fun _ y => y)]
  simp only [axisL,form,List.zipIdx,List.map,List.foldl]
  rfl

theorem combineR (w : F4) (i : Nat) :
    sum4 w (fun u v z r => form (right u v z r) i)=form (axisR w) i := by
  simp only [read_right,zero_add,plus4]
  rw [bit4 w (fun _ _ _ _ => 1),bit4 w (fun _ _ _ _ => exp .a),
    bit4 w (fun u _ _ _ => u),bit4 w (fun _ v _ _ => v),
    bit4 w (fun _ _ z _ => z),bit4 w (fun _ _ _ r => r)]
  simp only [axisR,form,List.zipIdx,List.map,List.foldl]
  rfl

end Xinghan.Marked.Contact.Span.Reach
