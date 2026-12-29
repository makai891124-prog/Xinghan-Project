import FifteenExchangeLayer

/-!
把一个坐标的贡献从一对列中剔除。连续做两次，第一步自由选取的列就不再出现。
-/
namespace Xinghan.Marked.Exchange

variable {S : Type}
variable {s : List S} {a b i j : S} {w g : S → S → Bool}
variable {u v z : S → Bool}

def tilt (z : S → Bool) (a : S) (u : S → Bool) (i : S) :=
  u i ^^ (z i && u a)

def trim (z : S → Bool) (a : S) (w : S → S → Bool) (i j : S) :=
  w i j ^^ pair z (w a) i j

def change (z : S → Bool) (a : S) (l : List (Layer S)) :=
  l.map fun m => (tilt z a m.1,tilt z a m.2)

theorem pair_tilt (z u v : S → Bool) (a i j : S) :
    trim z a (pair u v) i j = pair (tilt z a u) (tilt z a v) i j := by
  simp only [trim,tilt,pair,Bool.and_xor_distrib_left,Bool.and_xor_distrib_right]
  simp only [Bool.and_left_comm,Bool.and_comm,Bool.xor_assoc,Bool.xor_left_comm,
    Bool.xor_comm,xcancel]

theorem trim_add (w g : S → S → Bool) (z : S → Bool) (a i j : S) :
    trim z a (fun x y => w x y ^^ g x y) i j =
    (trim z a w i j ^^ trim z a g i j) := by
  simp only [trim,pair,Bool.and_xor_distrib_left,Bool.xor_assoc,Bool.xor_left_comm]

theorem sum_change (z : S → Bool) (a : S) (l : List (Layer S)) (i j : S) :
    trim z a (sum l) i j = sum (change z a l) i j := by
  induction l with
  | nil => simp [sum,change,trim,pair]
  | cons m l ih =>
    change trim z a (fun x y => pair m.1 m.2 x y ^^ sum l x y) i j =
      (pair (tilt z a m.1) (tilt z a m.2) i j ^^ sum (change z a l) i j)
    rw [trim_add,pair_tilt,ih]

theorem trim_collapse (z : S → Bool) (k : w a b = true) (i j : S) :
    trim (w a) b (trim z a w) i j = clear w a b i j := by
  change trim (w a) b (fun i j => w i j ^^ pair z (w a) i j) i j = _
  rw [trim_add,pair_tilt]
  have e : tilt (w a) b (w a) = fun _ => false := by
    funext x
    simp [tilt,k]
  simp [e,trim,clear,pair]

variable {l : List (Layer S)}

theorem Realizes.shift (p : Realizes s w l) (z : S → Bool) (i : a ∈ s) :
    Realizes s (trim z a w) (change z a l) := by
  intro x j y k
  rw [← sum_change,trim,trim,pair,pair,p _ j _ k,p _ i _ j,p _ i _ k]

end Xinghan.Marked.Exchange
