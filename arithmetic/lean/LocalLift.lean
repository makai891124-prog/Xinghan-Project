import RoughLift
namespace Xinghan.RoughLift
open Surgery CutRange HardCluster PrimeStep PeakDescent ForkScale Filter Finset
open scoped Classical

def insertOne (q p : ℕ) := p.Prime ∨ p = q

theorem edge_prime {x y : ℕ} (h : 2 < x) :
    Edge Nat.Prime x y ↔ Fall x y := by
  rw [← ray_iff h]
  exact ⟨fun f => f.resolve_left (by omega),fun f => .inr f⟩

theorem still_sink {m q : ℕ} (h : 2 < m) (no : ¬Split m) (t : 2*m < q) :
    stopAt (insertOne q) m := by
  rintro y (f|⟨k,a,b⟩)
  · omega
  exact no ((split_iff h).mpr ⟨y,(ray_iff h).mp ⟨k,
    a.resolve_right (by omega),b.resolve_right (by omega)⟩⟩)

theorem near_fork {m a b r : ℕ} (h : 2 < m) (no : ¬Split m)
    (g : Gate a b m r) (l : Low 2 r) (t : r ≤ 2*m) :
    ¬Join (insertOne (r+m)) r := by
  obtain ⟨y,⟨k,p,q⟩,_,i⟩ := l
  obtain ⟨w,u,_⟩ := g
  intro j
  obtain ⟨z,e,d⟩ := j m y (.inr ⟨w,.inr rfl,.inl u⟩)
    (.inr ⟨k,.inl p,.inl q⟩)
  cases e with
  | stop => have := le_drop d; omega
  | step f _ => exact still_sink h no (by omega) _ f

theorem along_exit {P : ℕ → Prop} {r z m : ℕ} (d : Drop P r z)
    (v : Drop P r m) (out : ¬Drop P z m) :
    ∃ u, u ≤ r ∧ Drop P u m ∧ ∃ y, Edge P u y ∧ ¬Drop P y m := by
  induction d with
  | stop => exact (out v).elim
  | @step u y z e _ ih =>
    by_cases i : Drop P y m
    · obtain ⟨w,g,f⟩ := ih i out
      exact ⟨w,g.trans (descend_lt e).le,f⟩
    exact ⟨u,le_rfl,v,y,e,i⟩

theorem point {m a b r : ℕ} (h : 2 < m) (no : ¬Split m)
    (g : Gate a b m r) (d : Drop Nat.Prime r 0) :
    ∃ u ≤ r, Drop (insertOne (r+m)) u m ∧ ¬Join (insertOne (r+m)) u := by
  obtain ⟨k,p,_⟩ := g
  have v : Drop (insertOne (r+m)) r m := .step (.inr ⟨k,.inr rfl,.inl p⟩) (.stop m)
  have e := transfer_drop (Q:=insertOne (r+m)) (fun _ t => .inl t) d
  have n : ¬Drop (insertOne (r+m)) 0 m := fun f => by have := le_drop f; omega
  exact exit_fork (fun u => u ≤ r) (fun _ _ s t => (descend_lt t).le.trans s)
    (still_sink h no (by omega)) (along_exit e v n)

theorem all_zero (gb : ∀ m, 2 < m → Split m) (x : ℕ) : Drop Nat.Prime x 0 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases z : x = 0
    · subst x; exact .stop 0
    by_cases g : 2 < x
    · obtain ⟨k,e⟩ := (split_iff g).mp (gb x g)
      exact .step ((edge_prime g).mpr e) (ih k e.lt)
    exact .step (.inl ⟨by omega,by omega,rfl⟩) (.stop 0)

theorem full (gb : ∀ m, 2 < m → Split m) (q r : ℕ) : Join (insertOne q) r := by
  intro u v _ _
  have h (x : ℕ) := transfer_drop (Q:=insertOne q) (fun _ t => .inl t) (all_zero gb x)
  exact ⟨0,h u,h v⟩

/-- Only test prefixes cut off at the newly reachable source.
The shifted bad set is allowed to be thin for each separate target. -/
theorem criterion {a b : ℕ} (raw : Abundance a b) (z : Live Nat.Prime 0) :
    (∀ m, 2 < m → Split m) ↔
      ∀ m, Typical (fun r => Gate a b m r → ∀ u ≤ r, Join (insertOne (r+m)) u) := by
  constructor
  · intro gb m
    exact mono_typ z fun _ _ _ u _ => full gb _ u
  intro w m h
  by_contra no
  obtain ⟨r,_,⟨d,v⟩,g⟩ := pick (n:=m) raw (Typical.and z (w m)) 0
  obtain ⟨u,k,_,j⟩ := point h no g d
  exact j (v g u k)

theorem uniform {a b : ℕ} (raw : Abundance a b) (z : Live Nat.Prime 0) :
    (∀ m, 2 < m → Split m) ↔
      ∃ K, ∀ q > K, Rough a b q → ∀ u ≤ q, Join (insertOne q) u := by
  constructor
  · exact fun gb => ⟨0,fun q _ _ u _ => full gb q u⟩
  rintro ⟨K,w⟩ m h
  by_contra no
  obtain ⟨r,k,d,g⟩ := pick (n:=m) raw z K
  obtain ⟨u,i,_,j⟩ := point h no g d
  exact j (w (r+m) (by omega) g.2.2 u (by omega))
end Xinghan.RoughLift
