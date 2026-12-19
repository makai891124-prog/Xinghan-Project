import ShiftRelay

namespace Xinghan.Absorb
open PrimeStep PeakDescent Orbit Finset
open scoped Classical

/-- Reflexivity also holds above B, where all vertices are isolated. -/
inductive Link (B x : ℕ) : ℕ → Prop where
  | stop : Link B x x
  | up {a b} : Fall a b → a ≤ B → Link B x b → Link B x a
  | down {a b} : Fall a b → a ≤ B → Link B x a → Link B x b

variable {B D x y z m n r : ℕ}

theorem Link.trans (p : Link B x y) (q : Link B y z) : Link B x z := by
  induction q with
  | stop => exact p
  | up f b _ ih => exact .up f b ih
  | down f b _ ih => exact .down f b ih

theorem Link.symm (p : Link B x y) : Link B y x := by
  induction p with
  | stop => exact .stop
  | up f b _ ih => exact (Link.down f b .stop).trans ih
  | down f b _ ih => exact (Link.up f b .stop).trans ih

theorem Link.mono (p : Link B x y) (b : B ≤ D) : Link D x y := by
  induction p with
  | stop => exact .stop
  | up f h _ ih => exact .up f (h.trans b) ih
  | down f h _ ih => exact .down f (h.trans b) ih

theorem Link.starts (p : Link B x y) (h : x ≠ y) : x ≤ B := by
  cases p.symm with
  | stop => contradiction
  | up _ i => exact i
  | down e i => exact e.lt.le.trans i

theorem Link.carry (p : Link B x y) (h : Cap B x) : Cap B y := by
  induction p with
  | stop => exact h
  | up f b _ ih => exact .up f b ih
  | down f b _ ih => exact .down f b ih

theorem link_zero : Link B 0 x ↔ Cap B x := by
  refine ⟨fun p => p.carry .zero,?_⟩
  intro h
  induction h with
  | zero => exact .stop
  | up f b _ ih => exact .up f b ih
  | down f b _ ih => exact .down f b ih

theorem subpath (b : x ≤ B) (p : Drain x y) : Link B x y := by
  induction p with
  | stop => exact .stop
  | cons f _ ih => exact (Link.down f b .stop).trans (ih (f.lt.le.trans b))

def Low (B x : ℕ) := ∀ y, Link B x y → x ≤ y
def Root (m : ℕ) := 2 < m ∧ ¬Split m

theorem least (B x : ℕ) : ∃ m, Link B x m ∧ Low B m := by
  have e : ∃ y, Link B x y := ⟨x,.stop⟩
  exact ⟨_,Nat.find_spec e,fun y h => Nat.find_min' e ((Nat.find_spec e).trans h)⟩

theorem Low.root (l : Low B x) (h : x ≤ B) (p : 0 < x) : Root x := by
  have u : ∀ z, ¬Fall x z := fun z e => e.lt.not_ge (l z (.down e h .stop))
  have a : 2 < x := lt_of_not_ge fun k => u 0 (.pin x p k)
  exact ⟨a,fun t => by obtain ⟨y,f⟩ := (split_iff a).mp t; exact u y f⟩

theorem Low.earlier (l : Low B x) (h : D ≤ B) : Low D x :=
  fun y e => l y (e.mono h)

def Touch (r m : ℕ) : Prop := ∃ u, Fall r u ∧ Link (r-1) m u
def Hit (r m : ℕ) : Prop := Low (r-1) m ∧ Touch r m
def Death (r m : ℕ) : Prop := m < r ∧ Low (r-1) m ∧ ¬Low r m

theorem Touch.lt (h : Touch r m) : m < r := by
  obtain ⟨u,f,e⟩ := h
  by_cases k : m=u
  · exact k.symm ▸ f.lt
  have := e.starts k
  have := f.lt
  omega

theorem Touch.join (h : Touch r m) : Link r m r := by
  obtain ⟨u,f,e⟩ := h
  exact .up f le_rfl (e.mono (by omega))

/-- With no child in this old component, the new level cannot leave it. -/
theorem fixed (hm : m < r) (p : Link r m x) (h : ¬Touch r m) : Link (r-1) m x := by
  induction p with
  | stop => exact .stop
  | @up a b f l _ ih =>
    by_cases e : a=r
    · subst a
      exact (h ⟨b,f,ih⟩).elim
    exact .up f (by omega) ih
  | @down a b f l _ ih =>
    by_cases e : a=r
    · subst a
      have := ih.symm.starts (by omega)
      omega
    exact .down f (by omega) ih

theorem rule : Death r m ↔ Hit r m ∧ ∃ n < m, Hit r n := by
  constructor
  · rintro ⟨a,l,u⟩
    unfold Low at u
    push_neg at u
    obtain ⟨x,p,b⟩ := u
    obtain ⟨n,t,hn⟩ := least (r-1) x
    have nl := hn _ t.symm
    have hmn := p.trans (t.mono (show r-1 ≤ r by omega))
    have e : ¬Link (r-1) m n := fun f => by have := l _ f;omega
    exact ⟨⟨l,Classical.byContradiction fun h => e (fixed a hmn h)⟩,n,by omega,hn,
      Classical.byContradiction fun h => e (fixed (by omega) hmn.symm h).symm⟩
  rintro ⟨⟨l,t⟩,n,b,_,v⟩
  exact ⟨t.lt,l,fun a => b.not_ge (a _ (t.join.trans v.join.symm))⟩

theorem Death.root (d : Death r m) : Root m := by
  obtain ⟨_,n,b,_⟩ := rule.mp d
  exact d.2.1.root (by have := d.1;omega) (by omega)

theorem Death.unique (h : Death r m) (k : Death B m) : r = B := by
  rcases lt_trichotomy r B with a|a|a
  · exact (h.2.2 (k.2.1.earlier (by omega))).elim
  · exact a
  exact (k.2.2 (h.2.1.earlier (by omega))).elim

end Xinghan.Absorb

