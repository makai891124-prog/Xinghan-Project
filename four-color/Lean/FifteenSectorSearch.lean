import FifteenSectorRemainder

/-!
同一时刻只保留一些真实到达的列。前沿张成性与每次转移、末次测试的线性足以保证不会把唯一出路漏掉。
-/
namespace Xinghan.Marked.Sector

/- Binary span. Only the evaluation and append maps on the selected
    frontier need to preserve addition. A retained column stays physical. -/
variable {α V : Type}

inductive Span (zero : V) (add : V → V → V) (cols : V → Prop) : V → Prop where
  | base : Span zero add cols zero
  | pick {x} : cols x → Span zero add cols x
  | sum {x y} : Span zero add cols x → Span zero add cols y → Span zero add cols (add x y)

structure Search (α V : Type) where
  start : V
  nil : V
  add : V → V → V
  step : α → V → V
  test : V → Bool
  preserves : ∀ e v w, step e (add v w) = add (step e v) (step e w)
  killed : ∀ e, step e nil=nil
  additive : ∀ v w, test (add v w)=(test v ^^ test w)
  reads_null : test nil=false

variable (s : Search α V)
def Search.read (l : List α) := l.foldr s.step s.start

def layer (cols : Nat → V → Prop) :=
  Span s.nil s.add (cols 0) s.start ∧
  (∀ k x, cols k x → ∃ l : List α, l.length=k ∧ s.read l=x) ∧
  (∀ k e x, cols k x → Span s.nil s.add (cols (k+1)) (s.step e x))

variable {s} {cols : Nat → V → Prop}

theorem advance (h : layer s cols) {k x} (e : α)
    (p : Span s.nil s.add (cols k) x) :
    Span s.nil s.add (cols (k+1)) (s.step e x) := by
  induction p with
  | base => rw [s.killed];exact .base
  | pick a => exact h.2.2 _ _ _ a
  | sum _ _ a b => rw [s.preserves];exact .sum a b

theorem reached (h : layer s cols) (l : List α) :
    Span s.nil s.add (cols l.length) (s.read l) := by
  induction l with
  | nil => exact h.1
  | cons e l ih => exact advance h e ih

theorem zero_layer (h : layer s cols) (d : Nat) :
    (∀ x, cols d x → s.test x=false) ↔
      ∀ l : List α, l.length=d → s.test (s.read l)=false := by
  constructor
  · intro all l a
    have expand (x : V) (b : Span s.nil s.add (cols d) x) : s.test x=false := by
      induction b with
      | base => exact s.reads_null
      | pick p => exact all _ p
      | sum _ _ u v => rw [s.additive,u,v];rfl
    exact expand _ (a ▸ reached h l)
  intro all x y
  obtain ⟨l,t,rfl⟩ := h.2.1 _ _ y
  exact all l t

theorem nonzero_layer (h : layer s cols) (d : Nat) :
    (∃ x, cols d x ∧ s.test x=true) ↔
      ∃ l : List α, l.length=d ∧ s.test (s.read l)=true := by
  constructor
  · rintro ⟨x,b,a⟩
    obtain ⟨l,t,rfl⟩ := h.2.1 _ _ b
    exact ⟨l,t,a⟩
  rintro ⟨l,r,e⟩
  apply Classical.byContradiction
  intro no
  have z : ∀ x, cols d x → s.test x=false := by
    intro x p;exact Bool.eq_false_iff.mpr (fun t => no ⟨x,p,t⟩)
  have := (zero_layer h d).mp z l r
  simp [e] at this

end Xinghan.Marked.Sector
