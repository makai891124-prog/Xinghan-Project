import AllEnd

namespace Xinghan.Force
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset
open scoped Classical

variable {x y u v r p q s t m n k d h l : ℕ} {U V S T F : Finset ℕ}

/-- D tests upper vertices by a sum, P tests lower ones by a difference.
The relation L fixes the permitted separation. -/
structure Spread where
  D : ℕ → Prop
  P : ℕ → Prop
  L : ℕ → ℕ → Prop
  reach : ∀ x y, D x → P y → L x y → Drain x y

namespace Spread

variable (A : Spread) (x y m : ℕ)

def Recorded (m : ℕ) := ∃ r, A.P r ∧ Drain r m
def Meets (y : ℕ) := ∃ r, A.P r ∧ CanJoin r y
def Cover (x y : ℕ) := ∃ u v, Drain x u ∧ A.D u ∧ A.L u v ∧ A.P v ∧ CanJoin v y

theorem included (h : A.Cover x y) : CanJoin x y := by
  obtain ⟨u,v,l,d,g,c,z,k,h⟩ := h
  exact ⟨z,descend (descend l (A.reach u v d c g)) k,h⟩

theorem low_difference (h : ¬CanJoin x y) (j : Drain x u) (d : A.D u)
    (l : A.L u v) (b : CanJoin v y) : ¬A.P v :=
  fun c => h (A.included x y ⟨u,v,j,d,l,c,b⟩)

theorem low_sum (h : ¬CanJoin x y) (j : Drain x u) (c : A.P v)
    (l : A.L u v) (b : CanJoin v y) : ¬A.D u :=
  fun d => h (A.included x y ⟨u,v,j,d,l,c,b⟩)

theorem rectangle (h : ¬CanJoin x y) (a : ∀ u ∈ U, Drain x u)
    (b : ∀ v ∈ V, CanJoin v y) (d : ∀ u ∈ U, ∀ v ∈ V, A.L u v) :
    (∀ u ∈ U, ¬A.D u) ∨ (∀ v ∈ V, ¬A.P v) := by
  by_cases j : ∀ u ∈ U, ¬A.D u
  · exact .inl j
  push Not at j
  obtain ⟨u,s,g⟩ := j
  exact .inr fun v t => A.low_difference x y h (a u s) g (d u s v t) (b v t)

theorem crowded (a : ∀ u ∈ U, Drain x u)
    (b : ∀ v ∈ V, CanJoin v y) (d : ∀ u ∈ U, ∀ v ∈ V, A.L u v)
    (s : (U.filter (fun u => ¬A.D u)).card < U.card)
    (t : (V.filter (fun v => ¬A.P v)).card < V.card) : CanJoin x y := by
  by_contra n
  rcases A.rectangle x y n a b d with k|k
  · exact s.not_ge (card_le_card (fun u z => mem_filter.mpr ⟨z,k u z⟩))
  exact t.not_ge (card_le_card (fun v z => mem_filter.mpr ⟨z,k v z⟩))

theorem window (a : ∀ u ∈ U, Drain x u) (d : ∀ u ∈ U, ∀ v ∈ V, A.L u v)
    (s : (U.filter (fun u => ¬A.D u)).card < U.card) (n : ¬CanJoin x y) :
    (V.filter (fun v => CanJoin v y)).card ≤ (V.filter (fun v => ¬A.P v)).card := by
  have j : ¬∀ u ∈ U, ¬A.D u := fun g => s.not_ge
    (card_le_card (fun u z => mem_filter.mpr ⟨z,g u z⟩))
  push Not at j
  obtain ⟨u,k,r⟩ := j
  apply card_le_card
  intro v h
  obtain ⟨l,b⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨l,A.low_difference x y n (a u k) r (d _ k _ l) b⟩

theorem reaches_fixed (s : A.Recorded m) :
    ∃ r, A.P r ∧ ∀ x, A.D x → A.L x r → Drain x m := by
  obtain ⟨r,k,t⟩ := s
  exact ⟨r,k,fun x d a => descend (A.reach x r d k a) t⟩

theorem first_record (s : A.Recorded m) :
    ∃ r, A.P r ∧ Drain r m ∧
      (∀ z < r, Drain z m → ¬A.P z) ∧ (∀ x, A.D x → A.L x r → Drain x m) := by
  have h : ∃ r, A.P r ∧ Drain r m := s
  obtain ⟨k,t⟩ := Nat.find_spec h
  exact ⟨_,k,t,fun z d b j => Nat.find_min h d ⟨j,b⟩,
    fun x d a => descend (A.reach x _ d k a) t⟩

end Spread
end Xinghan.Force

