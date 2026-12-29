import FifteenListenStore

/-!
只允许三处单独加一点。3 号线只把第一种翻转同其余三份区分，4 号线只区分第二种，8 号线只区分第三种。分别与原表的读数配对消去共同项。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}
variable {x y : State}

def tick (e : Nat) : Nat → P := fun i => if i=e then .a else .z

theorem three_steps :
    save (tick 3) = ⟨.a,.a,.b,.a,.a⟩ ∧
    save (tick 4) = ⟨.a,.z,.z,.b,.z⟩ ∧
    save (tick 8) = ⟨.a,.z,.z,.z,.a⟩ := ⟨rfl,rfl,rfl⟩

theorem isolate1 (x : State) :
    sound (merge x (save (tick 3))) + exp .a * sound x = exp x.first := by
  rw [three_steps.1]
  simp only [sound,merge,splash,addp _ P.a,addp _ P.b,exp_add]
  rw [swapAdd,doubleQ,zero_add,swapAdd,doubleQ,add0,← spread]
  rfl

theorem isolate2 (x : State) :
    sound (merge x (save (tick 4))) + sound x = exp .a * exp x.second := by
  rw [three_steps.2.1]
  simp only [sound,merge,zp]
  rw [swapAdd,doubleQ,zero_add,swapAdd,doubleQ,zero_add,swapAdd,doubleQ,add0]
  rw [addp x.second,exp_add]
  cases x.second <;> rfl

theorem isolate3 (x : State) :
    sound (merge x (save (tick 8))) + sound x = exp .b * exp x.third := by
  rw [three_steps.2.2]
  simp only [sound,merge,zp]
  rw [swapAdd,doubleQ,zero_add,swapAdd,doubleQ,zero_add,swapAdd,doubleQ,zero_add]
  rw [addp x.third,exp_add]
  cases x.third <;> rfl

end Xinghan.Marked.Listen
