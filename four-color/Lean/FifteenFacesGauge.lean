import FifteenFacesWire

/-!
所有单点题都同答，当且仅当面记号至多相差一次全局翻转。立方体的任意两面要么相邻，要么有共同邻面。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}
variable {F G : Paint}

def Same (x y : State) := ∀ p,fee p=1 → lamp (shape p) x=lamp (shape p) y

theorem known (h : Same x y) (a : Shows F x) (b : Shows G y)
    (e : Border) : e.read F=e.read G := by
  obtain ⟨u,t⟩ := face_question e
  have v := h _ u
  rw [t,edge_read e a,edge_read e b] at v
  exact v

theorem propagated (h : Same x y) (a : Shows F x) (b : Shows G y)
    (v w : Face) (f : v.1≠w.1) :
    (F v ^^ G v)=(F w ^^ G w) := by
  obtain ⟨i,t⟩ := Fee.left_over f
  have eq (a b c d : Bool) (e : (a ^^ b)=(c ^^ d)) : (a ^^ c)=(b ^^ d) := by
    revert e; cases a <;> cases b <;> cases c <;> cases d <;> decide
  rcases ordered (forward (forward t)) with ⟨u,k⟩|⟨u,k⟩
  · have m := known h a b ⟨i,v.2,w.2⟩
    simp only [Border.read,Border.left,Border.right] at m
    rw [← k,← u] at m
    exact eq _ _ _ _ m
  have m := known h a b ⟨i,w.2,v.2⟩
  simp only [Border.read,Border.left,Border.right] at m
  rw [← k,← u] at m
  exact (eq _ _ _ _ m).symm

theorem same_iff (a : Shows F x) (b : Shows G y) :
    Same x y ↔ ∃ z : Bool,∀ v,G v=(F v ^^ z) := by
  constructor
  · intro h
    let u : Face := (.z,false)
    refine ⟨F u ^^ G u,?_⟩
    intro v
    have d : (F u ^^ G u)=(F v ^^ G v) := by
      by_cases i : u.1=v.1
      · let w : Face := (turn u.1,false)
        have e : u.1≠w.1 := (orbit u.1).1
        exact (propagated h a b u w e).trans (propagated h a b v w (i ▸ e)).symm
      exact propagated h a b u v i
    rw [d]; simp
  rintro ⟨z,f⟩
  have e : Shows G x := (funext f).symm ▸ aux_flip a z
  exact fun _ t => covered e b _ (by omega)

end Xinghan.Marked.Listen.Hear.Faces
