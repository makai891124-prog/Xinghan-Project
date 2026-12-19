import AllRates

namespace Xinghan.InfiniteRows
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Late Finset Filter
open scoped Classical
variable {p q r m x y z a b t N B H i : ℕ} {F : ℕ → ℕ}

/-- Analytic hypotheses on the eligible rows. R will be the set of
targets with a common-source set of density one up to logarithmic losses. -/
structure Tables where
  P : ℕ → ℕ
  A : ℕ → Finset Token
  R : ℕ → Prop
  cost : ℕ → ℕ
  limit : ℕ → ℕ
  b : ℕ → ℝ
  zeros : R 0
  lower : ∀ x y, R x → Drain x y → R y
  validRow : ∀ j, ∀ t ∈ A j, valid (P j) t
  primeFree : ∀ j, ∀ t ∈ A j, ¬(small (P j) t).Prime ∧ ¬(large (P j) t).Prime
  inCore : ∀ j, ∀ t ∈ A j, R (small (P j) t)
  catchAll : ∀ y, R y → ∀ᶠ j : ℕ in atTop, ∀ t ∈ A j,
    Drain (small (P j) t) y ∧ Drain t.1 y
  pos : ∀ j, 0 < cost j
  size : ∀ j, j+4*limit j+cost j ≤ (A j).card
  init : Budget 0 (reserve P A cost b 0)
  last : ∀ j, 1 < Real.exp (-b j) * 2^(limit j)

namespace Tables
variable (T : Tables)

noncomputable def game : Game Token :=
  makeGame T.P T.A T.cost T.b T.limit T.validRow T.pos T.size T.init T.last

def low (f : ℕ → Token) (j : ℕ) := small (T.P j) (f j)
def high (f : ℕ → Token) (j : ℕ) := large (T.P j) (f j)

structure Solution (f : ℕ → Token) : Prop where
  member : ∀ j, f j ∈ T.A j
  edges : ∀ j, Ray (T.high f j) (T.low f j)
  primeFree : ∀ j, ¬(T.low f j).Prime ∧ ¬(T.high f j).Prime
  compat : Coherent (T.low f)
  observation : ∀ x, Seen (T.low f) x ↔ T.R x
  allThree : ∀ x, T.R x → ∀ᶠ j : ℕ in atTop, Drain (T.low f j) x ∧
    Drain (T.high f j) x ∧ Drain (f j).1 x
  twice : ∀ S : Finset ℕ, ∀ q, (S.filter fun i => (f i).1=q).card ≤ 2
  separate : ∀ j k, j < k → Disjoint (ends (T.P j) (f j)) (ends (T.P k) (f k))

theorem solve : ∃ f, T.Solution f := by
  obtain ⟨f,w,h⟩ := T.game.schedule
  have v (j : ℕ) : f j ∈ T.A j := w j
  have inj : Function.Injective f := by
    intro j k e
    rcases lt_trichotomy j k with d|d|d
    · exact ((h j k d).1 e).elim
    · exact d
    exact ((h k j d).1 e.symm).elim
  have seen (x : ℕ) : Seen (T.low f) x ↔ T.R x := by
    constructor
    · intro a
      obtain ⟨j,k⟩ := eventually_atTop.mp a
      exact T.lower _ _ (T.inCore j _ (v j)) (k j le_rfl)
    intro a
    filter_upwards [T.catchAll x a] with j b
    exact (b _ (v j)).1
  have e (j : ℕ) : Ray (T.high f j) (T.low f j) := token_ray (T.validRow _ _ (v j))
  refine ⟨f,v,e,fun j => T.primeFree _ _ (v j),⟨(seen 0).mpr T.zeros,
    fun j => (seen _).mpr (T.inCore _ _ (v j))⟩,seen,?_,twice inj,?_⟩
  · intro x k
    filter_upwards [T.catchAll x k] with j a
    obtain ⟨u,g⟩ := a _ (v j)
    exact ⟨u,.cons (edge (e j)) u,g⟩
  intro j k d
  apply disjoint_left.mpr
  intro x l g
  exact (h j k d).2 ⟨x,l,g⟩

end Tables
end Xinghan.InfiniteRows

