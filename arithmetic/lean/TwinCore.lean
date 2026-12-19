import PeakDensity
import RootCode

namespace Xinghan.TwinGate
open PrimeStep PeakDescent Orbit Absorb GapLift Finset
open scoped Classical

variable {m r p q a b d x y N : ℕ}

def Bypass (m : ℕ) := ∃ r ≤ 6*m, Fall r m ∧ ∃ y < m, Fall r y
def Locked (m : ℕ) := 2 < m ∧ ¬Bypass m
def Residue (m : ℕ) := Root m ∧ ¬Bypass m

theorem minimal (h : Locked m) (u : r ≤ 6*m) (e : Fall r m) (f : Fall r y) : m ≤ y :=
  le_of_not_gt fun k => h.2 ⟨r,u,e,y,k,f⟩

theorem private_parent (h : Locked m) (a : r ≤ 6*m) (e : Fall r m)
    (g : Locked x) (b : r ≤ 6*x) (f : Fall r x) : m=x :=
  le_antisymm (minimal h a e f) (minimal g b f e)

/-- Even a smaller child that can end at a different nonzero root suffices. -/
theorem clash (h : Root m) (e : Fall r m) (l : y < m) (f : Fall r y) : ¬JoinAt r := by
  intro j
  obtain ⟨z,p,q⟩ := j _ _ e f
  have t := drains_le q
  cases p with
  | stop => omega
  | cons k _ => exact h.2 ((split_iff h.1).mpr ⟨_,k⟩)

theorem pay (h : Root m) (p : Bypass m) :
    (∃ r ≤ 6*m, ¬JoinAt r) ∧ ∃ r ≤ 6*m, Death r m := by
  obtain ⟨r,a,e,y,b,f⟩ := p
  exact ⟨⟨r,a,clash h e b f⟩,h.lost.mpr (fun l =>
    b.not_ge (l y (.down f a (.up e a .stop))))⟩

/-- Every vertex has a path, of height at most six times its value,
to zero or to an uneliminated positive endpoint. -/
theorem strip (x : ℕ) :
    ∃ m ≤ x, Link (6*x) x m ∧ (m=0 ∨ Residue m) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases a : x ≤ 2
    · exact ⟨0,by omega,subpath (by omega) (baseGround a),Or.inl rfl⟩
    have step : ∀ y < x, Link (6*x) x y →
        ∃ m ≤ x, Link (6*x) x m ∧ (m=0 ∨ Residue m) := by
      intro y l e
      obtain ⟨m,u,p,g⟩ := ih y l
      exact ⟨m,by omega,e.trans (p.mono (by omega)),g⟩
    by_cases b : Split x
    · obtain ⟨y,f⟩ := (split_iff (show 2 < x by omega)).mp b
      exact step y f.lt (.down f (by omega) .stop)
    by_cases c : Bypass x
    · obtain ⟨r,u,e,y,l,f⟩ := c
      exact step y l (.down f u (.up e u .stop))
    exact ⟨x,le_rfl,.stop,Or.inr ⟨⟨by omega,b⟩,c⟩⟩

theorem remaining :
    (∀ x, PrimeReach x) ↔ ∀ m, Residue m → PrimeReach m := by
  refine ⟨fun h m _ => h m,?_⟩
  intro h x
  obtain ⟨m,_,p,g⟩ := strip x
  rcases g with e|k
  · subst m
    exact (link_zero.mp p.symm).ambient
  obtain ⟨B,c⟩ := reach_iff.mp (h m k)
  exact ((p.symm.mono (le_max_left _ B)).carry (c.mono (le_max_right _ _))).ambient

theorem finite_cover (h : ∀ m, ¬Residue m) (x : ℕ) : Cap (6*x) x := by
  obtain ⟨m,_,p,g⟩ := strip x
  have z := g.resolve_right (h m)
  subst m
  exact link_zero.mp p.symm

theorem bridge :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔
      ((∃ x, Root x) → ∃ m, Residue m ∧ ¬PrimeReach m) := by
  rw [no_roots,rigidity_iff_reach,remaining]
  constructor
  · rintro e ⟨x,h⟩
    by_contra! i
    exact e.mpr i x h
  intro u
  refine ⟨fun n m a => (n m a.1).elim,?_⟩
  intro g x hx
  obtain ⟨m,a,k⟩ := u ⟨x,hx⟩
  exact k (g m a)

/-- A direct arithmetic switch using the pair (a,2m+a) and a prime
on each inward translate. -/
theorem inward (s : Shift m a) (u : a ≤ 5*m) (hd : 0<d) (k : d<2*m)
    (p : (a+d).Prime) (v : (2*m+a-d).Prime) : Bypass m := by
  have e := shift_edge s
  have t := s.1
  by_cases l : d ≤ m
  · refine ⟨m+a,by omega,e,m-d,by omega,(ray_iff (by omega : 2 < m+a)).mp ?_⟩
    exact ⟨by omega,by rwa [show m+a+(m-d)=2*m+a-d by omega],
      by rwa [show m+a-(m-d)=a+d by omega]⟩
  refine ⟨m+a,by omega,e,d-m,by omega,(ray_iff (by omega : 2 < m+a)).mp ?_⟩
  exact ⟨by omega,by rwa [show m+a+(d-m)=a+d by omega],
    by rwa [show m+a-(d-m)=2*m+a-d by omega]⟩

theorem forbidden_progression (l : Locked m)
    (p : Shift m a) (q : Shift m (a+d)) (r : Shift m (a+d+d))
    (u : a+d ≤ 5*m) (h : 0<d) (k : d<2*m) : False := by
  exact l.2 (inward q u h k r.2.1
    (by rw [show 2*m+(a+d)-d=2*m+a by omega]; exact p.2.2))

end Xinghan.TwinGate

