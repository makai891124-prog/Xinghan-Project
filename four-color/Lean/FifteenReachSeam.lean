import FifteenReachMetric

/-!
旧侧三个共面端口在对偶图中两两相邻。任何一条穿到新侧又返回的捷径都无法把旧侧距离压低。用这个事实在接缝拼最短路证书。
-/
namespace Xinghan.Marked.Contact.Span.Reach
open Q
variable {n : Nat}

variable {V : Type}
variable {E F : V → V → Prop} {A B s : V → Prop} {d : V → Nat}
variable {p : Fin 3 → V} {r : Fin 3 → V → Nat}

structure Triangle (E F : V → V → Prop) (A B : V → Prop) (p : Fin 3 → V) : Prop where
  left : ∀ x y, E x y → A x ∧ A y
  right : ∀ x y, F x y → B x ∧ B y
  port : ∀ i, A (p i) ∧ B (p i)
  shared : ∀ x, A x → B x → ∃ i, x=p i
  clique : ∀ i j, i≠j → E (p i) (p j)

def through (p : Fin 3 → V) (d : V → Nat) (r : Fin 3 → V → Nat)
    (x : V) (i : Fin 3) := d (p i)+r i x

def nextCost (p : Fin 3 → V) (d : V → Nat) (r : Fin 3 → V → Nat) (x : V) :=
  let g := through p d r x
  least (g 0) (g 1) (g 2)

theorem shared_cost (g : Triangle E F A B p)
    (l : Exact E s A d) (h : ∀ i, Exact F (· = p i) B (r i)) (i) :
    nextCost p d r (p i)=d (p i) := by
  have u := any3 (through p d r (p i)) i
  change nextCost p d r (p i) ≤ d (p i)+r i (p i) at u
  rw [(h i).zero _ rfl,Nat.add_zero] at u
  apply Nat.le_antisymm u
  obtain ⟨j,e⟩ := index3 (through p d r (p i))
  show d (p i) ≤ least _ _ _
  rw [e]
  unfold through
  by_cases y : p i=p j
  · rw [y];omega
  have z : r j (p i)>0 := by
    have a := (h j).sharp (p i) (g.port i).2
    by_cases z : r j (p i)=0
    · rw [z] at a
      cases a with
      | start q => exact (y q).elim
    omega
  have b := l.bound _ _ (g.clique j i (by intro h;subst j;exact y rfl))
  omega

theorem unit_condition (h : ∀ i, Exact F (· = p i) B (r i)) (d : V → Nat)
    {x y} (f : F x y) : nextCost p d r y ≤ nextCost p d r x+1 := by
  obtain ⟨i,e⟩ := index3 (through p d r x)
  have t := any3 (through p d r y) i
  have a := (h i).bound x y f
  apply Nat.le_trans t
  show through p d r y i ≤ least _ _ _+1
  rw [e]
  unfold through
  omega


def union (E F : V → V → Prop) (x y : V) := E x y ∨ F x y

theorem attach (g : Triangle E F A B p)
    (l : Exact E s A d) (h : ∀ i, Exact F (· = p i) B (r i))
    (base : ∀ x, s x → A x) :
    ∃ d' : V → Nat, Exact (union E F) s (fun v => A v ∨ B v) d' ∧
      (∀ x, A x → d' x=d x) ∧ (∀ x, B x → d' x=nextCost p d r x) := by
  classical
  let cost := fun x => if A x then d x else nextCost p d r x
  have a (x) (m : A x) : cost x=d x := ite_eq_left m
  have b (x) (m : B x) : cost x=nextCost p d r x := by
    by_cases y : A x
    · obtain ⟨i,rfl⟩ := g.shared x y m
      exact (a _ y).trans (shared_cost g l h i).symm
    exact ite_eq_right y
  refine ⟨cost,⟨⟨?_,?_⟩,?_⟩,a,b⟩
  · intro x t;rw [a _ (base _ t),l.zero _ t]
  · intro x y f
    rcases f with k|k
    · obtain ⟨q,t⟩ := g.left _ _ k
      rw [a _ q,a _ t]
      exact l.bound _ _ k
    obtain ⟨q,t⟩ := g.right _ _ k
    rw [b _ q,b _ t]
    exact unit_condition h d k
  · intro x t
    rcases t with k|k
    · rw [a x k]
      exact append (l.sharp _ k) (Trail.start (E:=F) (s:=(· = x)) rfl)
        (fun _ _ e => Or.inl e) (fun _ _ e => Or.inr e)
    rw [b x k]
    obtain ⟨i,t'⟩ := index3 (through p d r x)
    show Trail _ _ _ (least _ _ _)
    rw [t']
    exact append (l.sharp _ (g.port i).1) ((h i).sharp _ k)
      (fun _ _ e => Or.inl e) (fun _ _ e => Or.inr e)

end Xinghan.Marked.Contact.Span.Reach
