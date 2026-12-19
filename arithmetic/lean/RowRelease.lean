import RowRank

namespace Xinghan.PrimeRows
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate Finset
open scoped Classical

variable {p q r m x y a b t N : ℕ}

/-- A completely finite check. The height cap is the rank of the first edge. -/
def Trapped (r m : ℕ) : Prop :=
  Birth r m ∧ ∀ z, Link (r+m) m z → 2 < z ∧ ¬Prior (r+m) (2*z)

theorem Immediate.conflict (h : Immediate r m) : ¬JoinAt r := by
  obtain ⟨y,d,f⟩ := (prior_upper h.1.2.1).mp h.2
  exact clash h.1.root (edge h.1.2.1) d (edge f)

theorem Immediate.dies (h : Immediate r m) : Death r m := by
  obtain ⟨y,d,f⟩ := (prior_upper h.1.2.1).mp h.2
  have e := edge h.1.2.1
  have k := e.lt
  have low : Low (r-1) m := by
    intro z v
    have h0 : ∀ u, Link (r-1) m u → u=m := by
      intro u w
      induction w with
      | stop => rfl
      | @up a b e bnd _ ih =>
        subst b
        have u := (first_iff.mp h.1).2.2 _
          ((ray_iff (h.1.1.trans e.lt)).mpr e)
        omega
      | @down a b e _ _ ih =>
        subst a
        exact (h.1.root.2 ((split_iff h.1.1).mpr ⟨b,e⟩)).elim
    exact (h0 _ v).ge
  exact ⟨k,low,fun l => d.not_ge (l _ (.down (edge f) le_rfl (.up e le_rfl .stop)))⟩

theorem Trapped.delay (h : Trapped r m) : ¬Cap (r+m) m := by
  intro k
  have := (h.2 0 (link_zero.mpr k).symm).1
  omega

theorem Trapped.small (h : Trapped r m) (l : Link (r+m) m x) (u : 2*x ≤ r+m) :
    Root x := by
  obtain ⟨a,n⟩ := h.2 x l
  refine ⟨a,fun k => ?_⟩
  obtain ⟨y,f⟩ := (split_iff a).mp k
  have := f.lt
  exact n (prior_iff.mpr ⟨y,.inl ((ray_iff a).mpr f),by omega⟩)

theorem Trapped.nochild (h : Trapped r m) (l : Link (r+m) m x)
    (e : Ray x y) : r+m ≤ x+y :=
  le_of_not_gt fun a => (h.2 _ l).2 (prior_iff.mpr ⟨y,.inl e,a⟩)

theorem Trapped.noparent (h : Trapped r m) (l : Link (r+m) m x)
    (e : Ray y x) : r+m ≤ x+y :=
  le_of_not_gt fun a => (h.2 _ l).2 (prior_iff.mpr ⟨y,.inr e,a⟩)

/-- Either the component contains the origin, or even after all later
edges in this finite height window one first edge remains trapped. -/
theorem contract (h : Incident x y) :
    Cap (x+y) x ∨ ∃ a b, Trapped a b ∧ a+b ≤ x+y ∧ Link (x+y) x b := by
  suffices H : ∀ n u v, u+v=n → Incident u v →
      Cap n u ∨ ∃ a b, Trapped a b ∧ a+b ≤ n ∧ Link n u b from H _ _ _ rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v eq inc
    by_cases k : ∃ z, Link n u z ∧ (z ≤ 2 ∨ Prior n (2*z))
    · obtain ⟨z,g,hz⟩ := k
      rcases hz with cz|hz
      · have hl : z ≤ n := by
          by_cases a : u=z
          · omega
          exact g.symm.starts (Ne.symm a)
        exact Or.inl (g.symm.carry ((baseGround cz).cap hl))
      obtain ⟨w,e,d⟩ := prior_iff.mp hz
      rcases ih _ d z w rfl e with s|⟨a,b,w,j,t⟩
      · exact Or.inl (g.symm.carry (s.mono d.le))
      exact Or.inr ⟨a,b,w,j.trans d.le,g.trans (t.mono d.le)⟩
    have L : ∀ z, Link n u z → 2 < z ∧ ¬Prior n (2*z) := fun z g =>
      ⟨lt_of_not_ge fun i => k ⟨z,g,.inl i⟩,fun i => k ⟨z,g,.inr i⟩⟩
    have j := inc.lift eq.le
    subst n
    rcases inc with f|f
    · exact Or.inr ⟨u,v,⟨⟨⟨(L v j).1,f,(L v j).2⟩,(L _ .stop).2⟩,
        fun z g => L _ (j.trans g)⟩,le_rfl,j⟩
    have t : Trapped v u := by
      unfold Trapped Birth First
      rw [Nat.add_comm v u]
      exact ⟨⟨⟨(L _ .stop).1,f,(L _ .stop).2⟩,(L _ j).2⟩,L⟩
    exact Or.inr ⟨v,u,t,by omega,.stop⟩

theorem no_traps (a : ∀ r m, ¬Trapped r m) (h : Incident x y) :
    Cap (x+y) x := by
  rcases contract h with k|⟨r,m,b,_⟩
  · exact k
  exact (a r m b).elim

theorem split_cap (a : ∀ r m, ¬Trapped r m) (l : 2 < x) (h : Split x) :
    Cap (2*x-3) x := by
  obtain ⟨y,e⟩ := (split_iff l).mp h
  have f := (ray_iff l).mpr e
  exact (no_traps a (show Incident x y from .inl f)).mono (by have := f.1;omega)

theorem no_traps_iff : (∀ r m, ¬Trapped r m) ↔ ∀ x y, Incident x y → Cap (x+y) x := by
  refine ⟨fun a _ _ h => no_traps a h,fun a r m h => ?_⟩
  have g := a r m (.inl h.1.1.2.1)
  exact h.delay (.down (edge h.1.1.2.1) g.le g)

end Xinghan.PrimeRows

