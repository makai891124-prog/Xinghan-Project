import FifteenCompassChoice

/-!
将两个完整候选的逐格差异放在同一套局部变量上。限制可走的位置，检验一份逐点标定能否同时解释所有已观测差异。
-/
namespace Xinghan.Marked.Compass

open Exchange DASMobius DASFoundations

variable {S : Type} {s : List S} {r a b c i j : S} {n : Nat}
variable {w v g : S → S → Bool} {f d : S → Bool}
variable {A : S → S → Prop} {x y : Bool}

def delta (w v : S → S → Bool) (i j : S) := w i j ^^ v i j

theorem delta_alt (w' : Alt w) (v' : Alt v) : Alt (delta w v) := by
  constructor
  · intro a; simp [delta,w'.diag,v'.diag]
  intro a b; rw [delta,delta,w'.symm a b,v'.symm a b]

theorem signed_diff (w v : S → S → Bool) (i j : S) :
    spin (delta w v i j) = spin (w i j) * spin (v i j) := spin_xor _ _

def FitsOn (A : S → S → Prop) (w v : S → S → Bool) (f : S → Bool) :=
  ∀ a b, A a b → reframe f w a b = v a b

theorem frame_link {a b : S} :
    reframe f w a b = v a b ↔ (f a ^^ f b) = delta w v a b := by
  rw [reframe,delta]
  rw [Bool.xor_comm (f a) (w a b),Bool.xor_assoc]
  constructor
  · intro e
    rw [← e,xcancel]
  intro e
  rw [e,xcancel]

theorem fits_on :
    FitsOn A w v f ↔ Solves A (delta w v) f :=
  ⟨fun h a b e => frame_link.mp (h a b e),fun h a b e => frame_link.mpr (h a b e)⟩

theorem restricted (g : BothWays A) (q : Alt w) (p : Alt v) :
    (∃ f, FitsOn A w v f) ↔ Stable A (delta w v) := by
  rw [← feasible g (delta_alt q p)]
  exact exists_congr fun _ => fits_on

theorem simultaneous (g : BothWays A) (q : Alt w) (p : Alt v)
    (can : Stable A (delta w v)) :
    (∀ x, ∃ f, FitsOn A w v f ∧ (f a ^^ f b) = x) ↔ ¬ Reach A (delta w v) a b := by
  simp only [fits_on]
  exact ambiguous g (delta_alt q p) can

theorem combine (m : ∀ a ∈ s, ∀ b ∈ s, A a b)
    (k : Solves A w f) (a : r ∈ s) : ∀ i ∈ s, ∀ j ∈ s, turn w r i j = false := by
  intro i u j v
  have e := Route.next ((across (m _ a _ u) w).thenGo (across (m _ u _ v) w)) (m _ v _ a)
  exact consistent k r _ e

end Xinghan.Marked.Compass
