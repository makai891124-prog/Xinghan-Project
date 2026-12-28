import FifteenJetMarks

/-!
前三层的原坐标是 s、d、p。每个读数都是一个二进制位，重复点按下标相加。证明四点下的亮端与五点下的暗端每问至多给一个新位。
-/
namespace Xinghan.Marked.Contact.Span.Reach.Tangent
open Q
variable {n : Nat}

open EndFilm
abbrev Reply := Bool × Bool × Bool

def layer (j : Nat) (f : Jet → Q) (k : EndFilm) (w : Word n) (s : Marks n) :=
  takeSum (fun r => f (center k w r)) j s

def answer (k : EndFilm) (w : Word n) (s : Marks n) : Reply :=
  (decide (layer 2 lo k w s=1),decide (layer 4 hi k w s=1),decide (layer 5 lo k w s=1))

theorem faithful (i : Nat) (f : Jet → Q) (p : ∀ a, f a=0 ∨ f a=1)
    (k) (w : Word n) (s : Marks n) :
    layer i f k w s=0 ∨ layer i f k w s=1 := by
  suffices t : ∀ (m : Nat) (g : Marks n → Q), (∀ a, g a=0 ∨ g a=1) →
      takeSum g m s=0 ∨ takeSum g m s=1 from t i _ (fun _ => p _)
  induction s with
  | nil =>
    rintro (_|m) g z
    · exact z []
    exact .inl rfl
  | cons x s ih =>
    rintro (_|m) g z
    · exact z []
    rw [takeSum]
    rcases ih (m+1) g z with a|a <;>
      rcases ih m (fun l => g (x::l)) (fun _ => z _) with b|b <;> simp [a,b]

theorem projections (x : Jet) : (lo x=0 ∨ lo x=1) ∧ (hi x=0 ∨ hi x=1) := by
  have h (a : Q) : echo a=0 ∨ echo a=1 := by
    rcases a with _|(_|_|_) <;> decide
  exact ⟨h _,h _⟩

theorem known (k l : EndFilm) (w v : Word n) (p : lit k=lit l) (s : Marks n) :
    layer 2 lo k w s=layer 2 lo l v s :=
  same_sum _ _ _ _ (same2 k l w v p)

theorem fixed4 (w v : Word n) (s : Marks n) :
    layer 4 hi D w s=layer 4 hi D v s :=
  same_sum _ _ _ _ (same4 w v)

def bright (z : State n) (s : Marks n) := answer (typeOf z.1) z.2 s

theorem mark_lit (u : Bool) : lit (typeOf u)=true := by cases u <;> rfl

theorem no_three (x y : State n) {s : Marks n} (h : s.length≤3) :
    bright x s=bright y s := by
  unfold bright answer
  rw [known _ (typeOf y.1) _ y.2 ((mark_lit _).trans (mark_lit _).symm)]
  have v (k w) : layer 4 hi k w s=0 := vanish_sum _ _ _ (by omega)
  have z (k w) : layer 5 lo k w s=0 := vanish_sum _ _ _ (by omega)
  rw [v,v,z,z]

theorem no_four (w v : Word n) {s : Marks n} (h : s.length≤4) :
    answer D w s=answer D v s := by
  unfold answer
  rw [known D D w v rfl,fixed4 w v]
  have z (u) : layer 5 lo D u s=0 := vanish_sum _ _ _ (by omega)
  rw [z,z]

theorem one_four {s : Marks n} (h : s.length≤4) {x y : State n}
    (e : (bright x s).2.1=(bright y s).2.1) : bright x s=bright y s := by
  change decide (layer 4 hi (typeOf x.1) x.2 s=1)=decide (layer 4 hi (typeOf y.1) y.2 s=1) at e
  unfold bright answer
  rw [known _ (typeOf y.1) _ y.2 ((mark_lit _).trans (mark_lit _).symm),e]
  have z (k w) : layer 5 lo k w s=0 := vanish_sum _ _ _ (by omega)
  rw [z,z]

theorem one_five {s : Marks n} {w v : Word n}
    (e : (answer D w s).2.2=(answer D v s).2.2) : answer D w s=answer D v s := by
  change decide (layer 5 lo D w s=1)=decide (layer 5 lo D v s=1) at e
  unfold answer
  rw [known D D w v rfl,fixed4 w v,e]

end Xinghan.Marked.Contact.Span.Reach.Tangent
