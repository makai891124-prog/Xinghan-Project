import FifteenPortsFit

/-!
每个入选位置可以填正号或负号，剩下的位置共同检查它。任意合法实现在程序中可原样恢复到统一轮换。全部灭灯恰好等价于未选位置的零集合覆盖了所有符号选择。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

variable [DecidableEq E]

def trial (f : List (Star E)) (b : Star E → Bool) := realize f (fun v => if b v then .a else .b)

def signs (x : E → P) (v : Star E) := decide (turn v x=.a)

omit [DecidableEq E] in
theorem forward (p : Proper f x) (m : v∈f) :
    (if signs x v then P.a else .b)=turn v x := by
  have w := ((pass_split ..).mp (p _ m)).2
  rw [signs]
  revert w
  cases turn v x <;> decide

theorem trial_back (p : Proper f x) (a : e∈edges f) (c : Joined f) :
    ∃ j, Along f x (trial f (signs x)) j := by
  let y := trial f (signs x)
  have q := tune_all f (fun v => if signs x v then P.a else .b)
  have m (v : Star E) (h : v∈f) : total v (diff x y)=.z :=
    total_diff v ((pass_split ..).mp (p _ h)).1 (q.1 _ h)
  have s : silent (f.map total) (diff x y) := by
    intro r k
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp k
    exact m _ h
  have o : Observer (listens f) (diff x y) := by
    intro v k
    apply diff_silent (linear_turn v)
    exact ((q.2 _ k).trans (forward p (seen f k))).symm
  refine recovers (x:=x) (y:=y) a c ?_
  intro v h
  have t := all_seen f _ s o _ h
  rw [turn,cancelp] at t
  exact zero_angle (m v h) t

def survives (f : List (Star E)) (b : Star E → Bool) :=
  ∀ v∈f,v∉listens f → turn v (trial f b) ≠ .z

theorem leftovers (f : List (Star E)) (b : Star E → Bool) :
    Proper f (trial f b) ↔ survives f b := by
  constructor
  · intro p v h _
    exact ((pass_split ..).mp (p _ h)).2
  · intro s v m
    have q := tune_all f (fun v => if b v then P.a else .b)
    apply (pass_split ..).mpr
    refine ⟨q.1 _ m,?_⟩
    by_cases h : v∈listens f
    · rw [trial,q.2 _ h]
      split <;> decide
    · exact s _ m h

theorem dual_control (a : e∈edges f) (c : Joined f) :
    check f (draw f)=1 ↔ ∃ b,survives f b := by
  rw [(draw_rule a c).1]
  constructor
  · rintro ⟨x,p⟩
    obtain ⟨_,h⟩ := trial_back p a c
    exact ⟨signs x,(leftovers ..).mp (along_law p h)⟩
  · rintro ⟨b,t⟩
    exact ⟨trial f b,(leftovers ..).mpr t⟩

theorem cover_iff (a : e∈edges f) (c : Joined f) :
    check f (draw f)=0 ↔
      ∀ b,∃ v∈f,v∉listens f ∧ turn v (trial f b)=.z := by
  have h : check f (draw f)=0 ↔ ¬∃ b,survives f b := by
    rw [← dual_control a c,dark_result a c,(draw_rule a c).1]
  rw [h]
  simp [survives]

end Xinghan.Marked.Ports
