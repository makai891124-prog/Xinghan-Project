import FifteenPathUse

/-!
一次错报，任意多个线性排列的组。总共能问 n+d 次，当且仅当 d 个不可分割的整份容量能覆盖各组长度。下界允许组内任意二点问，上界只用相邻与单点。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

variable {s : Blocks n} {o : Order s} {c : Spent n} {z : Reads} {i j k t : Nat}

theorem execute (o : Order s) {d} (a : deals s d) :
    Walk o (n+d) (fun _ => 0) := by
  obtain ⟨l,rfl,b⟩ := a
  rw [show n+l.length=o.todo.length+l.length by rw [o.count]]
  refine lay (todo:=o.todo) (l:=[]) (z:=fun _ => false)
    (fun _ _ => Or.inl (by simp)) (fun x h => (o.elements x).mp h) ?_
  intro z c h
  apply follow (start h (fun x => by simpa using o.elements x))
  intro j
  simpa using b j

/-- No additional distant comparisons within a group can reduce the
    worst-case cost. Conversely a path inside every group suffices. -/
theorem path_exact (o : Order s) (d : Nat) :
    Walk o (n+d) (fun _ => 0) ↔ deals s d :=
  ⟨fun h => allocate h.blocks,execute o⟩

theorem survey_exact (o : Order s) (d : Nat) :
    Survey s (n+d) (fun _ => 0) ↔ deals s d :=
  ⟨allocate,fun h => (execute o h).blocks⟩

theorem minimum (o : Order s) (t : Nat) :
    Walk o t (fun _ => 0) ↔ ∃ d, t=n+d ∧ deals s d := by
  constructor
  · intro h
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (at_least_n h.blocks.forget)
    exact ⟨d,rfl,allocate h.blocks⟩
  rintro ⟨d,rfl,a⟩
  exact execute o a

end Xinghan.Marked.Contact.Span.Echo.Local
