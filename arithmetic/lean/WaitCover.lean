import DoorCount

namespace Xinghan.GapLift
open PrimeStep PeakDescent Orbit Finset
open scoped Classical

variable {m B q x y : ℕ}

/-- An edge pointing into x from x+q. -/
def Shift (x q : ℕ) : Prop := 3 ≤ q ∧ q.Prime ∧ (2*x+q).Prime

theorem shift_edge (e : Shift x q) : Fall (x+q) x := by
  rcases e with ⟨a,b,c⟩
  apply (ray_iff (by omega : 2 < x+q)).mp
  exact ⟨by omega, by rwa [show x+q+x = 2*x+q by omega], by simpa⟩

theorem edge_shift (h : 2 < x) (e : Fall y x) : Shift x (y-x) := by
  have l := e.lt
  obtain ⟨hp,hq,k⟩ := e.form (by omega)
  exact ⟨by omega,hq,by rwa [show 2*x+(y-x)=y+x by omega]⟩

/-- A common ancestor suffices for undirected reach at the same height. -/
def Meet (B m : ℕ) : Prop := ∃ r ≤ B, Ground r ∧ Drain r m

theorem Meet.path (h : Meet B m) : Cap B m := by
  obtain ⟨_,b,g,d⟩ := h
  exact d.forward (g.cap b)

/-- All heights for which this vertex has no incoming edge yet. -/
noncomputable def wait (B x : ℕ) : Finset ℕ :=
  (Icc x B).filter fun b => ∀ r ≤ b, ¬Fall r x

noncomputable def cone (B m : ℕ) : Finset ℕ :=
  (dark B).filter fun x => Drain x m

noncomputable def cost (B m : ℕ) : ℕ :=
  ∑ x ∈ cone B m, (wait B x).card

theorem delay_iff (h : 2 < x) (b : ℕ) :
    b ∈ wait B x ↔ x ≤ b ∧ b ≤ B ∧ ∀ q, Shift x q → b < x+q := by
  simp only [wait, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨i,j⟩,k⟩
    exact ⟨i,j,fun q f => lt_of_not_ge fun g => k _ g (shift_edge f)⟩
  rintro ⟨i,j,k⟩
  refine ⟨⟨i,j⟩,fun r hr f => ?_⟩
  have := k _ (edge_shift h f)
  have := f.lt
  omega

theorem delay_bound (e : Shift x q) (B : ℕ) : (wait B x).card ≤ q := by
  have h : wait B x ⊆ Ico x (x+q) := by
    intro b h
    obtain ⟨i,j⟩ := mem_filter.mp h
    exact mem_Ico.mpr ⟨(mem_Icc.mp i).1,lt_of_not_ge fun k => j _ k (shift_edge e)⟩
  simpa using card_le_card h

/-- At every unresolved height the largest ancestor of m pays for that height. -/
theorem cover (h : ¬Meet B m) :
    Icc m B ⊆ (cone B m).biUnion (wait B) := by
  intro b hb
  obtain ⟨l,u⟩ := mem_Icc.mp hb
  let A := (range (b+1)).filter fun x => Drain x m
  have pos : A.Nonempty := ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),.stop _⟩⟩
  obtain ⟨j,d⟩ := mem_filter.mp (max'_mem A pos)
  rw [mem_range] at j
  have g : ¬Ground (A.max' pos) := fun g => h ⟨_,by omega,g,d⟩
  refine mem_biUnion.mpr ⟨A.max' pos,mem_filter.mpr ⟨dm.mpr ⟨by omega,g⟩,d⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,u⟩,?_⟩⟩
  intro r hr f
  have hr' : r ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega),.cons f d⟩
  exact f.lt.not_ge (le_max' A r hr')

theorem lower (h : ¬Meet B m) : B+1-m ≤ cost B m := by
  have hh := (card_le_card (cover h)).trans card_biUnion_le
  rw [Nat.card_Icc] at hh
  exact hh

theorem meet_of_cost (h : cost B m < B+1-m) : Meet B m :=
  Classical.byContradiction fun n => h.not_ge (lower n)

theorem small_shifts {k : ℕ}
    (small : ∀ x ∈ cone B m, ∃ q ≤ k, Shift x q) :
    cost B m ≤ (scans B).card * k := by
  have s : cone B m ⊆ scans B := (filter_subset _ _).trans (dark_sub B)
  calc
    cost B m ≤ ∑ _x ∈ cone B m, k := by
      apply sum_le_sum
      intro x hx
      obtain ⟨q,hq,e⟩ := small x hx
      exact (delay_bound e B).trans hq
    _ = (cone B m).card * k := by simp
    _ ≤ _ := Nat.mul_le_mul_right k (card_le_card s)

theorem short_path {k : ℕ}
    (t : (scans B).card*k < B+1-m)
    (small : ∀ x ∈ cone B m, ∃ q ≤ k, Shift x q) : Cap B m :=
  (meet_of_cost ((small_shifts small).trans_lt t)).path

theorem obstruction {k : ℕ}
    (h : ¬Meet B m) (t : (scans B).card*k < B+1-m) :
    ∃ x ∈ cone B m, ∀ q ≤ k, ¬Shift x q := by
  by_contra! n
  exact h (meet_of_cost ((small_shifts n).trans_lt t))

end Xinghan.GapLift

