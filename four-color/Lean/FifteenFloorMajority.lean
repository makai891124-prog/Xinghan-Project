import FifteenFloorSix

/-!
任选三张彼此不同的六人表。一次问话只有两个回答，至少两张表的多数派落在同一侧。余下预算还要九点。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}
variable {a b' c' t : Border} {i j : P}

theorem many_six (x : State) (f : P → Bool) :
    ∃ b : Bool, 3≤cards (branch (people (diagonal f)) x b) :=
  many x (by rw [six_people]; exact Int.le_refl _)

theorem same_side (i j k : Bool) : i=j ∨ i=k ∨ j=k := by
  cases i <;> cases j <;> cases k <;> decide

theorem two_large (x : State) : ∃ b : Bool, Tied (branch (remain []) x b) := by
  let f := fun _ : P => false
  let g := fun i : P => decide (i=.a)
  let h := fun i : P => decide (i=.b)
  have sub (m : P → Bool) : Holds (people (diagonal m)) (remain []) :=
    behind (by simp [Silent])
  have three {m n : P → Bool} {z : Bool} (u : Apart (people (diagonal m)) (people (diagonal n)))
      (a : 3≤cards (branch (people (diagonal m)) x z))
      (b : 3≤cards (branch (people (diagonal n)) x z)) : Tied (branch (remain []) x z) :=
    two_sixes x (sub _) (sub _) (price_field _) (price_field _) u a b
  obtain ⟨i,a⟩ := many_six x f
  obtain ⟨j,b⟩ := many_six x g
  obtain ⟨k,c⟩ := many_six x h
  rcases same_side i j k with rfl|rfl|rfl
  · exact ⟨i,three (m:=f) (n:=g) (z:=i) (anchor (f:=f) (g:=g) (i:=.z) (j:=.a) rfl (by decide)) a b⟩
  · exact ⟨i,three (m:=f) (n:=h) (z:=i) (anchor (f:=f) (g:=h) (i:=.z) (j:=.b) rfl (by decide)) a c⟩
  exact ⟨j,three (m:=g) (n:=h) (z:=j) (anchor (f:=g) (g:=h) (i:=.z) (j:=.a) rfl (by decide)) b c⟩

theorem rush {k : Bool → Physical} (e : exact (remain []) (fork p k)) :
    fee p+9≤worst fee (fork p k) := by
  obtain ⟨z,f⟩ := two_large (shape p)
  have v := ninth (less e z) (under (any_group (only_b _) (by decide)) _ _) f
  rw [worst]
  cases z <;> omega

end Xinghan.Marked.Listen.Hear.Floor
