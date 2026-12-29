import FifteenMeetingFree

/-!
比较两套坐标架，不用假定它们给出了相同的逐区标签。所有方向变化恰好按同一对组同时翻转。
-/
namespace Xinghan.Marked.Meeting

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)
open MovingOrigin (Place Chart)

variable {S : Type} {G : Graph S} {p q f r : S → Bool} {fs : List (Face S)}
variable {v w : S → S → Bool} {i j k a b : S} {s : List S}

def sum (p q : S → Bool) := fun i => p i ^^ q i

theorem xor4 (x y z t : Bool) :
    (x ^^ y ^^ (z ^^ t)) = (x ^^ z ^^ (y ^^ t)) := by
  simp only [Bool.xor_assoc]
  rw [Bool.xor_left_comm y]

theorem p_agree (g : Split G v p) (h : Split G v f) (e : G.edge i j) :
    sum p f i=sum p f j := by
  rw [← zero,sum,sum,xor4,g _ _ e,h _ _ e,Bool.xor_self]

theorem q_agree (g : Alternates G v q) (h : Alternates G v r) :
    Constant G v (sum q r) := by
  intro a b e
  rw [← zero,sum,sum,xor4,(one _ _).mpr (g _ _ e),(one _ _).mpr (h _ _ e),Bool.xor_self]

theorem shift (g : Alternates G v q) (k : Constant G v f) : Alternates G v (sum q f) := by
  intro a b e
  rw [← one,sum,sum,xor4,k _ _ e,Bool.xor_self,Bool.xor_false]
  exact (one _ _).mpr (g _ _ e)

def changes (v : S → S → Bool) (p q f r : S → Bool) (i j : S) :=
  v i j && (direction p q i j ^^ direction f r i j)

theorem changed (e : Side G v i j) :
    changes v p q f r i j = (sum p f i ^^ (sum q r i ^^ sum q r j)) := by
  rw [changes,e.2,Bool.true_and,direction,direction,Bool.xor_assoc (p i) (q i),Bool.xor_assoc (f i) (r i),xor4 (p i),xor4 (q i)]
  rfl

theorem all_changes (l : Fits G v p q) (h : Fits G v f r) :
    Allowed G v (changes v p q f r) := by
  have t : Constant G v (sum p f) := fun _ _ e => p_agree l.1 h.1 e.1
  refine ⟨fun i j e => by simp [changes,e.2],?_⟩
  intro i j a b e z u
  rw [changed e,changed z,together (q_agree l.2 h.2) u]
  rcases u with ⟨d,k⟩|⟨d,k⟩
  · rw [by_block t d]
  rw [by_block t d,p_agree l.1 h.1 z.1]

theorem shifted (g : Fits G v p q) (t : Constant G v f) :
    Fits G v p (sum q f) := ⟨g.1,shift g.2 t⟩

theorem switch_eq (p q f : S → Bool) (i j : S) :
    (direction p q i j ^^ direction p (sum q f) i j) = (f i ^^ f j) := by
  simp only [direction,sum]
  cases p i <;> cases q i <;> cases q j <;> cases f i <;> cases f j <;> rfl

end Xinghan.Marked.Meeting
