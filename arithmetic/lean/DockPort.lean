import BridgePort

namespace Xinghan.Flight
open Surgery PrimeStep PeakDescent CutRange HardCluster Filter Finset
open scoped Classical
variable {x y v t X a b r : ℕ} {S : Finset ℕ}

def DoubleDock (X b t : ℕ) :=
  t%6 = 1 ∧ Edge Nat.Prime (t+3) t ∧
  ∀ s, s=t ∨ s=t+3 →
    Enough (fun v => Plain v s) (4*X) b ∧
    Enough (fun v => ∃ z, Plain v z ∧ Plain z s) (4*X) b

theorem thicken {A B : ℕ → Prop} (h : Enough A X b) (e : ∀ i, A i → B i) :
    Enough B X b := by
  apply le_trans h
  apply Nat.mul_le_mul_right
  apply card_le_card
  exact fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,e p (mem_filter.mp hp).2⟩

theorem berth (d : DoubleDock X b t) : Dock X b t 3 := by
  intro c
  obtain ⟨k,j,h⟩ := d
  by_cases e : c%3=0
  · by_cases p : c%2=0
    · apply thicken (h t (.inl rfl)).1
      intro v f
      exact ⟨by have := complement f;unfold Same;omega,.step (basic f) (.hit rfl)⟩
    · apply thicken (h (t+3) (.inr rfl)).1
      intro v f
      exact ⟨by have := complement f;unfold Same;omega,.step (basic f) (.step j (.hit rfl))⟩
  by_cases p : c%2=0
  · apply thicken (h (t+3) (.inr rfl)).2
    rintro v ⟨z,f,g⟩
    exact ⟨by have := complement f;have := complement g;unfold Same;omega,
      .step (basic f) (.step (basic g) (.step j (.hit rfl)))⟩
  apply thicken (h t (.inl rfl)).2
  rintro v ⟨z,f,g⟩
  exact ⟨by have := complement f;have := complement g;unfold Same;omega,
    .step (basic f) (.step (basic g) (.hit rfl))⟩

theorem six_steps (g : Rect X a b) (k : DoubleDock X b t) :
    ∀ x, High X a x → Ends Nat.Prime t 6 x :=
  fun _ h => universal g h (berth k)

theorem path_transfer (c : Cut r S) (h : x < r) (p : Drop Nat.Prime x y) :
    x ∈ S ↔ y ∈ S := by
  induction p with
  | stop => rfl
  | @step u v z e _ ih =>
    refine Iff.trans ?_ (ih ((descend_lt e).trans h))
    rcases e with f|g
    · exact iff_of_false (fun q => by have := c.inside _ q;omega)
        (fun q => by have := c.inside _ q;omega)
    exact c.closed _ h _ g

theorem uniform_cut (g : Rect X a b) (k : DoubleDock X b t) (c : Cut r S)
    (hx : x < r) (hy : y < r) (p : High X a x) (q : High X a y) : x ∈ S ↔ y ∈ S :=
  (path_transfer c hx (realize (six_steps g k _ p))).trans
    (path_transfer c hy (realize (six_steps g k _ q))).symm

def Sweep (N a b : ℕ) := ∀ X ≥ N, Rect X a b ∧
  ∃ t, DoubleDock X b t ∧ Drop Nat.Prime t 0

def Cold (N a x : ℕ) := ∀ X ≥ N, ¬High X a x

theorem obstruction {N : ℕ} (s : Sweep N a b) (c : Cut r S) (h : x ∈ S) :
    Cold N a x := by
  intro M u p
  obtain ⟨g,t,f,j⟩ := s M u
  have z := merge_drop (realize (six_steps g f _ p)) j
  have v := (path_transfer c (c.inside x h).2 z).mp h
  have := c.inside _ v
  omega

/-- All heights, using only the smaller arithmetic tests on the selected cut. -/
def Frozen (N a r : ℕ) := ∃ (S : Finset ℕ) (x y : ℕ), Cut r S ∧ Cross r S x y ∧
    ∀ t ∈ S, Cold N a t

theorem sharp_test {N : ℕ} (s : Sweep N a b) (reach : ∀ k, PrimeReach k) :
    BinaryGoldbach ↔ ∀ r, ¬Frozen N a r := by
  rw [cut_criterion reach]
  constructor
  · rintro f r ⟨W,i,j,c,k,_⟩
    exact f r ⟨W,i,j,c,k⟩
  rintro f r ⟨W,i,j,c,k⟩
  exact f r ⟨W,i,j,c,k,fun _ h => obstruction s c h⟩

end Xinghan.Flight
