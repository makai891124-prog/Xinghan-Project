import FifteenFacesHunt

/-!
只留下第 1、2 组。免费题全灭。两批互不相交的候选，可以分别计算留下的数目再相加。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}

def Holds (g h : Event) := ∀ x, g x=true → h x=true
def Apart (g h : Event) := ∀ x, g x=true → h x=true → False
def PaidOnly (g : Event) := ∀ x, g x=true → x.total≠P.z

theorem use_sub (u : Holds h g) (a : exact g s) : exact h s :=
  fun x y i j => a x y (u x i) (u y j)

theorem chain (t : Holds d h) (k : Holds h g) : Holds d g :=
  fun x f => k x (t x f)

theorem narrowing (a : State) (t : Bool) (g : Event) : Holds (branch g a t) g :=
  fun _ h => (Bool.and_eq_true_iff.mp h).1

theorem follow (u : Holds h g) (a : State) (t : Bool) :
    Holds (branch h a t) (branch g a t) := by
  intro x f
  have b := Bool.and_eq_true_iff.mp f
  exact Bool.and_eq_true_iff.mpr ⟨u _ b.1,b.2⟩

theorem follows (u : Holds h g) {a : State} {t : Bool}
    (p : ∀ x,h x=true → lamp a x=t) : Holds h (branch g a t) := by
  intro x f
  simp [branch,u _ f,p _ f]

theorem elsewhere {r : P} (u : Holds h g) (m : Stratum r h) {a : State}
    (p : a.total≠r) : Holds h (branch g a false) :=
  follows u (fun x f => different (by rwa [m x f]))

theorem still (u : Holds h g) (k : PaidOnly g) : PaidOnly h :=
  fun x f => k x (u x f)

theorem sub_sum (a : Holds h g) (b : Holds d g) (e : Apart h d) :
    cards h+cards d≤cards g := by
  unfold cards
  rw [← all_add]
  apply all_step
  intro x
  cases j : h x <;> cases i : d x
  · cases g x <;> decide
  · rw [b x i]; decide
  · rw [a x j]; decide
  exact (e _ j i).elim

theorem avoid (a : Apart g h) (q : State) (i : Bool) :
    Apart (branch g q i) (branch h q i) :=
  fun x u v => a x (narrowing _ _ _ x u) (narrowing _ _ _ x v)

theorem under (u : PaidOnly g) (a : State) (t : Bool) : PaidOnly (branch g a t) :=
  still (narrowing _ _ _) u

theorem pay_one (k : PaidOnly g) : Costly 1 g := by
  intro p f
  have a : (shape p).total=P.z := by
    cases e : (shape p).total with
    | z => rfl
    | a => have := one_cost e; omega
    | b => have := two_cost e; omega
  exact ⟨false,fun x t => different (a ▸ (k x t).symm)⟩

theorem skip (k : PaidOnly g) (f : fee p=0) :
    Holds g (branch g (shape p) false) := by
  apply follows (fun _ a => a)
  intro x t
  apply different
  cases e : (shape p).total with
  | z => exact (k x t).symm
  | a => have := one_cost e; omega
  | b => have := two_cost e; omega

end Xinghan.Marked.Listen.Hear.Floor
