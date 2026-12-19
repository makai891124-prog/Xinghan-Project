import NearFan
import NearEntry

namespace Xinghan.Near
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force Recede Flight
open scoped Classical
variable {S P : ℕ → Prop} {x y u v r s t p q m n k h B H a b l M : ℕ}
variable {U V F T J Z : Finset ℕ}

def Many (r M : ℕ) (U V Z : Finset ℕ) (k : ℕ) :=
  ∃ W : Finset (Finset ℕ), W.card = k ∧
    (∀ J ∈ W, FlightPair r M U V Z J) ∧
    ∀ J ∈ W, ∀ T ∈ W, J ≠ T → Disjoint J T

theorem Supply.pack (a : Supply r M k U V Z) (l : n ≤ k) : Many r M U V Z n := by
  induction n with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    obtain ⟨W,c,t,d⟩ := ih (by omega)
    let R := W.biUnion id
    have cap : R.card ≤ 24*k := by
      refine card_biUnion_le.trans ?_
      have z := sum_le_sum (s:=W) (fun J b => (t J b).size)
      rw [sum_const,smul_eq_mul,c] at z
      exact le_trans z (by omega)
    obtain ⟨J,f,o⟩ := a.one (by omega) cap
    have p (T) (u : T ∈ W) : Disjoint J T :=
      o.mono_right (fun i a => mem_biUnion.mpr ⟨T,u,a⟩)
    have v : J ∉ W := by
      intro q
      obtain ⟨i,s⟩ := f.ne
      exact disjoint_left.mp (p _ q) s s
    refine ⟨insert J W,by rw [card_insert_of_notMem v,c],?_,?_⟩
    · intro T u
      rcases mem_insert.mp u with e|e
      · exact e.symm ▸ f
      exact t _ e
    intro T u A v z
    rcases mem_insert.mp u with e|e <;> rcases mem_insert.mp v with q|q
    · exact (z (e.trans q.symm)).elim
    · subst T; exact p _ q
    · subst A; exact (p _ e).symm
    exact d _ e _ q z

theorem actual (j : Track x y n k F) : Walk x y n := by
  induction j with
  | stop => exact .stop _
  | cons e _ ih => exact .step (edge e) ih

theorem full (g : FlightPair r M U V Z J) (a : Supply r M k U V Z) :
    ∃ n ≤ Force.span r M, ∃ F ⊆ J, Track r M n (toll r M) F := by
  obtain ⟨z,d,v,i,y,_,n,T,c,s,rfl⟩ := g
  have e := a.first z d
  have f := a.last v i
  obtain ⟨b,p⟩ := align e f
  rw [b] at s
  rw [p] at c
  obtain ⟨W,t,l⟩ := c.snoc f
  have u := Track.cons (as_ray e) t
  rw [skip e,zero_add] at u
  refine ⟨_,s,_,?_,u⟩
  intro w h
  have j : w ∈ W → w ∈ T ∪ {v} ∪ labels v M := fun z => l z
  unfold ticket up low middle at *
  split_ifs at * <;> simp only [mem_union,mem_insert,mem_singleton,notMem_empty] at * <;> grind

def ForkBy (r h : ℕ) :=
  ∃ x y n, Walk r x n ∧ n ≤ h ∧ Fall r y ∧ ¬CanJoin x y

theorem Entry.deep (e : Entry P S M) (g : Region S)
    (a : Supply r M k U V Z) (w : FlightPair r M U V Z J)
    (z : ∀ y ∈ Z, y < M ∧ P y) :
    ForkBy r ((failures P M).card + Force.span r M) := by
  obtain ⟨x,i,n,b,d⟩ := e.short
  obtain ⟨j,l,T,_,p⟩ := full w a
  obtain ⟨_,_,_,_,y,s,_⟩ := w
  obtain ⟨q,u⟩ := z _ s
  exact ⟨x,y,_,(actual p).glue d,Nat.add_le_add b l,
    edge (as_ray (a.other y s)),fun h => e.least y q u (g.joins_hit i h)⟩

theorem separate (e : Entry P S M)
    (a : Supply r M k U V Z) (w : FlightPair r M U V Z J)
    (z : ∀ y ∈ Z, y < M ∧ P y) (d : ∀ y ∈ Z, Ground y) (u : ∀ y ∈ U, Ground y) :
    ∃ t ∈ U, ∃ y ∈ Z, Fall r t ∧ Fall r y ∧ CanJoin t y ∧ Hits S t ∧
      ¬Hits S y ∧ ∀ b, Drain t b → Drain y b → ¬Hits S b := by
  obtain ⟨t,i,v,j,y,q,n,F,c,_,_⟩ := w
  obtain ⟨x,h,g0⟩ := e.lands
  have m := e.least y (z _ q).1 (z _ q).2
  refine ⟨t,i,y,q,edge (as_ray (a.first _ i)),edge (as_ray (a.other _ q)),
    ⟨0,u _ i,d _ q⟩,⟨x,h,descend c.path (.cons (edge (as_ray (a.last _ j))) g0)⟩,m,?_⟩
  rintro b _ l ⟨s,k,w⟩
  exact m ⟨s,k,descend l w⟩

end Xinghan.Near
