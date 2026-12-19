import ShiftBridge
namespace Xinghan.StarBirth
open PrimeStep PeakDescent Orbit Absorb Relay Finset
open scoped Classical
set_option maxHeartbeats 1500000
variable {x y z u v a b i j q p d r t s m n k B D : ℕ}
variable {A U V T : Finset ℕ}

def Small (x a : ℕ) : Prop :=
  3 ≤ a ∧ a ≤ x ∧ a.Prime ∧ (2*x-a).Prime

def Armed (r x : ℕ) (A T : Finset ℕ) : Prop :=
  ∃ d ∈ T, ∃ y ∈ kids (r+d), r+d-y ∈ A ∧ r+d-y ≤ x ∧ Echo x (r+d-y)

theorem armed_hit (f : FirstRay r x) (h : Armed r x A T) : Tests r x T := by
  obtain ⟨d,i,y,j,_,b,e⟩ := h
  have := f.2.1.1
  exact ⟨d,i,y,j,by omega,e⟩

theorem armed_small (h : Armed r x A T) : ∃ a ∈ A, Small x a := by
  obtain ⟨d,_,y,j,m,b,e⟩ := h
  have g : Ray (r+d) y := (mem_filter.mp j).2
  have := g.1
  refine ⟨_,m,by omega,b,g.2.2,?_⟩
  rcases e with e|e
  · exact e.2
  have := e.1
  omega

theorem armed_equiv (f : FirstRay r x) (h : Covers r T) :
    Armed r x A T ↔ ∃ a ∈ A, Small x a := by
  refine ⟨armed_small,?_⟩
  rintro ⟨a,g,k,v,u,z⟩
  have := f.2.1.1
  obtain ⟨d,i,e⟩ := h a k (by omega) u
  have p : Ray (r+d) (r+d-a) := by
    refine ⟨by omega,?_,?_⟩
    · rwa [show r+d+(r+d-a) = 2*(r+d)-a by omega]
    rwa [show r+d-(r+d-a) = a by omega]
  refine ⟨d,i,r+d-a,(kid (by omega : 2<r+d)).mpr (PrimeRows.edge p),?_⟩
  rw [show r+d-(r+d-a)=a by omega]
  exact ⟨g,v,.inl ⟨by omega,z⟩⟩

theorem menus_complete (h : 2 < x) (v : x ≤ B) :
    (∃ a ∈ Icc 3 B, Small x a) ↔ Split x := by
  constructor
  · rintro ⟨a,_,_,l,u,b⟩
    exact ⟨2*x-a,a,b,u,by omega,by omega⟩
  rintro ⟨p,q,u,g,e,w⟩
  have := g.two_le
  have := u.eq_two_or_odd
  refine ⟨q,mem_Icc.mpr ⟨by omega,by omega⟩,by omega,by omega,g,?_⟩
  rwa [show 2*x-q=p by omega]

theorem bridge_residual (labels times : ℕ → Finset ℕ) :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔
    ((∃ r x, FirstRay r x ∧ ¬ Armed r x (labels x) (times r) ∧
        ¬ ∃ a ∈ Icc 3 x, Small x a) →
       ((∃ x, Naked x) ∨ ∃ s, Seed s ∧ ∀ r, ¬Fee r s)) := by
  constructor
  · rintro h ⟨r,x,f,_,v⟩
    by_contra! e
    have a : ParallelogramRigidity := rigidity_iff_reach.mpr
      (reach_seed.mpr ⟨e.1,all_retire.mpr e.2⟩)
    exact no_roots.mp (h.mpr a) x ⟨f.1,fun z => v ((menus_complete f.1 le_rfl).mpr z)⟩
  intro h
  rw [stars_only]
  rintro ⟨r,l⟩
  have p : ∃ x, Fresh r x := by
    rcases l with ⟨x,_,j,_,_⟩|j
    · exact ⟨x,j⟩
    obtain ⟨x,b⟩ := j.1
    exact ⟨x,j.2 _ b⟩
  obtain ⟨x,w⟩ := p
  obtain ⟨j,b⟩ := (fresh_test w.1).mp w
  have := j.1
  have := w.1.lt
  have f : FirstRay r x := ⟨j.1,(ray_iff (by omega : 2 < r)).mpr w.1,
    fun t l g => b t l (PrimeRows.edge g)⟩
  exact h ⟨r,x,f,fun z => no_first_echo w j.1 (armed_hit f z),
    fun z => j.2 ((menus_complete f.1 le_rfl).mp z)⟩

def Live (x : ℕ) : Prop := Split x ∧ ∃ r, r ≤ 6*x ∧ FirstRay r x

theorem live_of_ray (k : 2 < x) (s : Split x) (f : Ray r x) (b : r ≤ 6*x) :
    Live x := by
  have ne : ∃ z, Ray z x := ⟨r,f⟩
  exact ⟨s,Nat.find ne,(Nat.find_min' ne f).trans b,k,Nat.find_spec ne,
    fun _ a => Nat.find_min ne a⟩

theorem blocked (l : Live x) (p : ∀ a ∈ A, ¬(2*x-a).Prime) :
    ∃ r, r ≤ 6*x ∧ FirstRay r x ∧ (∀ T, ¬Armed r x A T) ∧
        (∀ T, Covers r T → Tests r x T) := by
  obtain ⟨s,r,b,g⟩ := l
  refine ⟨r,b,g,fun T h => ?_,fun T t => (ready g t).mpr s⟩
  obtain ⟨a,j,k⟩ := armed_small h
  exact p a j k.2.2.2

theorem gap_family_force (P : ℕ) (g : P.Prime) (h : 10 ≤ P) (j : P=2*x+q)
    (w : q.Prime) (v : 3 ≤ q) (b : q ≤ x)
    (gap : ∀ n, n < P → P ≤ n+k → ¬n.Prime) (key : q ≤ k) :
    FirstRay (x+q) x ∧ ∀ A, (∀ a ∈ A, a+q ≤ k) → ∀ T, ¬ Armed (x+q) x A T := by
  constructor
  · refine ⟨by omega,⟨by omega,?_,?_⟩,?_⟩
    · rwa [show x+q+x=P by omega]
    · rwa [show x+q-x=q by omega]
    rintro t f ⟨e,r,_⟩
    exact gap (t+x) (by omega) (by omega) r
  intro A e T a
  obtain ⟨u,i,m⟩ := armed_small a
  have := m.2.1
  have := e _ i
  exact gap (2*x-u) (by omega) (by omega) m.2.2.2

end Xinghan.StarBirth
