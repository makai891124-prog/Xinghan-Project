import FifteenWheelPowers

/-!
同一横档有 r 个点时连同横档本身共有 r+1 份一次式。两边所得的次数不相同，且知道一端便确定另一端。
-/
namespace Xinghan.Marked.Wheel

open Q
def legal (r u v : Nat) : Prop := u≤2 ∧ v≤2 ∧ u≠v ∧ u+v=r+1
instance legalDec (r u v : Nat) : Decidable (legal r u v) := by
  unfold legal
  infer_instance

/-- Choose the share travelling to the next column, if it exists. -/
def advance (r m : Nat) :=
  let u := 2-m
  let v := r+m-1
  if m≤2 ∧ legal r u v then some v else none

theorem rule (r m v : Nat) : advance r m=some v ↔
    ∃ u, m+u=2 ∧ legal r u v := by
  simp only [advance]
  split <;> unfold legal at *
  · rw [Option.some.injEq]; constructor
    · intro e; exact ⟨2-m,by omega,by omega⟩
    · rintro ⟨u,k,h⟩;omega
  simp;omega

theorem divide_same {f g : Nat → Nat → Q} {r : Nat}
    (h : ∀ u v, legal r u v → f u v=g u v) : divide r f=divide r g := by
  match r with
  | 0 => rw [divide,divide,h 1 0 (by decide),h 0 1 (by decide)]
  | 1 => rw [divide,divide,h 2 0 (by decide),h 0 2 (by decide)]
  | 2 => rw [divide,divide,h 2 1 (by decide),h 1 2 (by decide)]
  | _+3 => rfl

theorem split_next (r m : Nat) (f : Nat → Bool) :
    divide r (fun u v => if m+u=2 then bit (f v) else 0) =
      bit ((advance r m).any f) := by
  by_cases k : (advance r m)=none
  · have h (u v : Nat) (p : legal r u v) : m+u≠2 :=
      fun e => by have a := (rule _ _ _).mpr ⟨u,e,p⟩;rw [k] at a;cases a
    rw [k,divide_same (g:=fun _ _ => 0) (fun u v p => ite_eq_right (h u v p))]
    match r with
    | 0 | 1 | 2 | _+3 => rfl
  obtain ⟨v,l⟩ := Option.ne_none_iff_exists'.mp k
  obtain ⟨u,e,h⟩ := (rule _ _ _).mp l
  unfold legal at h
  rw [l,Option.any_some]
  match r with
  | 0 | 1 | 2 =>
    rw [divide]
    split <;> split
    all_goals first | omega | (rw [add0];congr 2;omega) | (rw [zero_add];congr 2;omega)
  | _+3 => omega

end Xinghan.Marked.Wheel
