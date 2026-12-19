import RelayPivot
namespace Xinghan.StarBirth
open PrimeStep PeakDescent Orbit Absorb Relay Finset
open scoped Classical
variable {x y z u v a b i j q p d r t s m n k B D : ℕ}

/-- The root and the vertices touched by at least one edge up to B. -/
def Seen (B x : ℕ) := x = 0 ∨ (x ≤ B ∧ ∃ y, Fall x y) ∨ ∃ t ≤ B, Fall t x

def Fresh (r x : ℕ) := Fall r x ∧ ¬Seen (r-1) x

def Seed (r : ℕ) := (∃ x, Fall r x) ∧ ∀ x, Fall r x → Fresh r x

def Naked (x : ℕ) := ∀ B, ¬Seen B x

theorem cap_seen (p : Cap B x) : Seen B x := by
  cases p with
  | zero => exact .inl rfl
  | up f b _ => exact .inr (.inl ⟨b,_,f⟩)
  | down f b _ => exact .inr (.inr ⟨_,b,f⟩)

theorem alone (v : ¬Seen B x) (p : Link B x y) : x = y := by
  cases p.symm with
  | stop => rfl
  | up f b _ => exact (v (.inr (.inl ⟨b,_,f⟩))).elim
  | down f b _ => exact (v (.inr (.inr ⟨_,b,f⟩))).elim

theorem fresh_test (e : Fall r x) :
    Fresh r x ↔ Root x ∧ ∀ t < r, ¬Fall t x := by
  have h := e.lt
  constructor
  · intro a
    have p : x ≠ 0 := fun k => a.2 (.inl k)
    have q : ¬∃ y, Fall x y := fun k => a.2 (.inr (.inl ⟨by omega,k⟩))
    have i : 2 < x := lt_of_not_ge fun k => q ⟨0,.pin _ (by omega) k⟩
    exact ⟨⟨i,fun j => q ((split_iff i).mp j)⟩,
      fun t l g => a.2 (.inr (.inr ⟨_,by omega,g⟩))⟩
  rintro ⟨⟨i,j⟩,b⟩
  refine ⟨e,?_⟩
  rintro (z|⟨_,v⟩|⟨s,l,k⟩)
  · omega
  · exact j ((split_iff i).mpr v)
  exact b s (by omega) k

theorem fresh_break (f : Fresh r x) (e : Fall r y) (d : x ≠ y) :
    Merge r ∧ ¬JoinAt r := by
  have k : Merge r := ⟨_,_,f.1,e,fun p => d (alone f.2 p)⟩
  exact ⟨k,k.fails⟩

theorem seed_quiet (z : Seed r) (p : Link r r x) : x = r ∨ Fall r x := by
  induction p with
  | stop => exact .inl rfl
  | @up a b f l _ ih =>
    have := f.lt
    rcases ih with e|e
    · omega
    by_cases w : a = r
    · exact .inl w
    exact ((z.2 b e).2 (.inr (.inr ⟨a,by omega,f⟩))).elim
  | @down a b f l _ ih =>
    rcases ih with e|e
    · exact .inr (e ▸ f)
    have := e.lt
    exact ((z.2 a e).2 (.inr (.inl ⟨by omega,b,f⟩))).elim

theorem seed_no (z : Seed r) : ¬Cap r r := by
  intro a
  rcases seed_quiet z (link_zero.mpr a).symm with p|p
  · obtain ⟨x,w⟩ := z.1
    have := w.lt
    omega
  exact (z.2 0 p).2 (.inl rfl)

theorem descend (r : ℕ) (u : ∃ y, Fall r y) :
    Cap r r ∨ ∃ s ≤ r, Seed s ∧ Link r r s := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases h : Seed r
    · exact .inr ⟨r,le_rfl,h,.stop⟩
    have w : ∃ x, Fall r x ∧ Seen (r-1) x := by
      by_contra! k
      exact h ⟨u,fun x e => ⟨e,k x e⟩⟩
    obtain ⟨x,e,v⟩ := w
    have hr := e.lt
    have go : ∀ t < r, (∃ y, Fall t y) → Link r r t →
        Cap r r ∨ ∃ s ≤ r, Seed s ∧ Link r r s := by
      intro t l occ p
      rcases ih t l occ with a|⟨s,k,b,c⟩
      · exact .inl (p.symm.carry (a.mono l.le))
      exact .inr ⟨s,k.trans l.le,b,p.trans (c.mono l.le)⟩
    rcases v with a|⟨_,f⟩|⟨t,k,f⟩
    · exact .inl (.up e le_rfl (a.symm ▸ Cap.zero))
    · exact go x hr f (.down e le_rfl .stop)
    exact go t (by omega) ⟨_,f⟩ (.up f (by omega) (.down e le_rfl .stop))

theorem reduce_seen (u : Seen B x) :
    Cap B x ∨ ∃ s ≤ B, Seed s ∧ Link B x s := by
  have g : ∀ r ≤ B, (∃ y, Fall r y) → Link B x r →
       Cap B x ∨ ∃ s ≤ B, Seed s ∧ Link B x s := by
    intro r l e p
    rcases descend r e with a|⟨s,b,h,q⟩
    · exact .inl (p.symm.carry (a.mono l))
    exact .inr ⟨s,b.trans l,h,p.trans (q.mono l)⟩
  rcases u with a|⟨l,e⟩|⟨r,k,f⟩
  · exact .inl (a.symm ▸ Cap.zero)
  · exact g _ l e .stop
  exact g _ k ⟨_,f⟩ (.up f k .stop)

theorem immediate : (∀ r, ¬Seed r) ↔ ∀ B x, Seen B x → Cap B x := by
  constructor
  · intro a B x v
    exact (reduce_seen v).resolve_right fun ⟨_,_,h,_⟩ => a _ h
  exact fun h r p => seed_no p (h r r (.inr (.inl ⟨le_rfl,p.1⟩)))

theorem reach_seed :
    (∀ x, PrimeReach x) ↔ (∀ x, ¬Naked x) ∧ (∀ s, Seed s → PrimeReach s) := by
  constructor
  · intro h
    refine ⟨?_,fun s _ => h s⟩
    intro x t
    obtain ⟨B,k⟩ := reach_iff.mp (h x)
    exact t B (cap_seen k)
  rintro ⟨q,h⟩ x
  have i : ∃ B, Seen B x := Classical.byContradiction fun k =>
    q x (fun B t => k ⟨_,t⟩)
  obtain ⟨B,g⟩ := i
  rcases reduce_seen g with u|⟨s,l,a,b⟩
  · exact u.ambient
  obtain ⟨D,p⟩ := reach_iff.mp (h s a)
  exact ((b.symm.mono (le_max_left B D)).carry (p.mono (le_max_right _ _))).ambient

end Xinghan.StarBirth

