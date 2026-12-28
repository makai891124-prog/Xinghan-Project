import FifteenReachSteps

/-!
面邻接上的路径与最短路证书。一个达到每个位置的路径给出上界，沿任何一步至多增加一的势函数给出下界。
-/
namespace Xinghan.Marked.Contact.Span.Reach
open Q
variable {n : Nat}

variable {V : Type} {E : V → V → Prop} {s : V → Prop}

inductive Trail (E : V → V → Prop) (s : V → Prop) : V → Nat → Prop where
  | start {x} (p : s x) : Trail E s x 0
  | next {x y d} (p : Trail E s x d) (q : E x y) : Trail E s y (d+1)

structure Potential (E : V → V → Prop) (s : V → Prop) (d : V → Nat) : Prop where
  zero : ∀ x, s x → d x=0
  bound : ∀ x y, E x y → d y≤d x+1

structure Exact (E : V → V → Prop) (s use : V → Prop) (d : V → Nat) : Prop
    extends Potential E s d where
  sharp : ∀ x, use x → Trail E s x (d x)

theorem shortest {use d} (h : Exact E s use d) {v k} (t : Trail E s v k) :
    d v≤k := by
  induction t with
  | start p => rw [h.zero _ p];exact Nat.le_refl _
  | next p q ih =>
    have a := h.bound _ _ q
    omega

theorem append {F G : V → V → Prop} {x y i j}
    (a : Trail E s x i) (b : Trail F (· = x) y j)
    (l : ∀ x y, E x y → G x y) (r : ∀ x y, F x y → G x y) :
    Trail G s y (i+j) := by
  induction b with
  | @start z t =>
    change z=x at t
    subst z
    rw [Nat.add_zero]
    induction a with
    | start k => exact .start k
    | next _ k ih => exact .next ih (l _ _ k)
  | next _ t ih =>
    rw [← Nat.add_assoc]
    exact .next ih (r _ _ t)

theorem less3 (a b c : Nat) : least a b c≤a ∧ least a b c≤b ∧ least a b c≤c := by
  unfold least;omega
theorem index3 (g : Fin 3 → Nat) :
    ∃ i, least (g 0) (g 1) (g 2)=g i := by
  unfold least
  by_cases t : g 0≤min (g 1) (g 2)
  · exact ⟨0,by omega⟩
  by_cases p : g 1≤g 2
  · exact ⟨1,by omega⟩
  exact ⟨2,by omega⟩

theorem any3 (g : Fin 3 → Nat) (i : Fin 3) :
    least (g 0) (g 1) (g 2)≤g i := by
  have k : i=0 ∨ i=1 ∨ i=2 := by revert i;decide
  rcases k with rfl|rfl|rfl <;> unfold least <;> omega

end Xinghan.Marked.Contact.Span.Reach
