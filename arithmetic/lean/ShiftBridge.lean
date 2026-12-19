import ShiftTensor
import ShiftTable
namespace Xinghan.StarBirth
open PrimeStep PeakDescent Orbit Absorb Relay Finset
open scoped Classical
variable {x y z u v a b i j q p d r t s m n k B D : ℕ}

theorem tensor_bridge (T : ℕ → Finset ℕ) (height : ℕ → ℕ)
    (d : ∀ r : ℕ, Word (height r) → ℕ)
    (cover : ∀ r, Covers r (T r))
    (surj : ∀ r, ∀ u ∈ T r, ∃ i, d r i = u) :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔
    ((∃ r x, FirstRay r x ∧ ∀ i, transform (height r) (readings r x (T r) (d r)) i = 0) →
      ((∃ x, Naked x) ∨ ∃ s, Seed s ∧ ∀ r, ¬Fee r s)) := by
  constructor
  · rintro h ⟨r,x,f,v⟩
    by_contra! e
    have a : ParallelogramRigidity := rigidity_iff_reach.mpr
      (reach_seed.mpr ⟨e.1,all_retire.mpr e.2⟩)
    have g : Split x := by
      by_contra j
      exact no_roots.mp (h.mpr a) _ ⟨f.1,j⟩
    obtain ⟨i,t⟩ := (tensor_test r x (T r) (d r) (surj r)).mpr
      ((ready f (cover r)).mpr g)
    exact t (v i)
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
  apply h
  refine ⟨r,x,f,fun i => ?_⟩
  by_contra g
  exact no_first_echo w j.1 ((tensor_test r x (T r) (d r) (surj r)).mp ⟨i,g⟩)

theorem finite_gap (T : Finset ℕ) (a : ∀ r x, FirstRay r x → Tests r x T)
    (u : q.Prime) (v : 3 ≤ q) (B : ℕ) :
    ∃ d ∈ T, ∃ b > B, b.Prime ∧ (b+2*(q+d)).Prime := by
  obtain ⟨x,h,k,f⟩ := force_first u v B
  obtain ⟨d,i,y,j,l,z⟩ := a _ _ ⟨by omega,k,f⟩
  have w : Ray (x+q+d) y := (mem_filter.mp j).2
  have := w.1
  rcases z with z|z
  · refine ⟨d,i,2*x-(x+q+d-y),by omega,z.2,?_⟩
    rw [show 2*x-(x+q+d-y)+2*(q+d)=x+q+d+y by omega]
    exact w.2.1
  have := z.1
  omega

theorem one_gap (T : Finset ℕ) (a : ∀ r x, FirstRay r x → Tests r x T)
    (u : q.Prime) (v : 3 ≤ q) :
    ∃ d ∈ T, ∀ B : ℕ, ∃ b > B, b.Prime ∧ (b+2*(q+d)).Prime := by
  by_contra! l
  choose! f g using l
  obtain ⟨d,i,b,j,s,t⟩ := finite_gap T a u v (T.sup f)
  exact g d i b (lt_of_le_of_lt (le_sup i) j) s t
end Xinghan.StarBirth
