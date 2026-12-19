import AllEscape

namespace Xinghan.InfiniteRows
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Late Finset Filter
open scoped Classical
variable {p q r m x y z a b t N B H i : ℕ} {F : ℕ → ℕ}

def Common (F : ℕ → ℕ) (m : ℕ) := ∃ y, Drain m y ∧ Seen F y
def Lit (F : ℕ → ℕ) (H m : ℕ) := ∃ y, Link H m y ∧ Seen F y
def Arrival (F : ℕ → ℕ) (H m : ℕ) :=
  m < H ∧ ¬Lit F (H-1) m ∧ Lit F H m

theorem Common.reach (s : Coherent F) (h : Common F m) : PrimeReach m := by
  obtain ⟨y,t,d⟩ := h
  exact travel (subpath le_rfl t) (visible_reach s d)

theorem terminal_test (s : Coherent F) :
    (∀ x, Common F x) ↔ ∀ x, Root x → Seen F x := by
  constructor
  · intro h x e
    obtain ⟨y,g,v⟩ := h x
    cases g with
    | stop => assumption
    | cons f _ => exact (e.2 ((split_iff e.1).mpr ⟨_,f⟩)).elim
  intro h x
  obtain ⟨y,d,k⟩ := terminal_path x
  by_cases b : y ≤ 2
  · exact ⟨0,descend d (baseGround b),s.1⟩
  have l : 2 < y := by omega
  refine ⟨y,d,h y ⟨l,fun a => ?_⟩⟩
  obtain ⟨z,e⟩ := (split_iff l).mp a
  exact k z e

theorem Lit.carry (g : Lit F B m) (v : Link B x m) : Lit F B x := by
  obtain ⟨y,t,d⟩ := g
  exact ⟨y,v.trans t,d⟩

theorem Lit.mono (g : Lit F B m) (u : B ≤ H) : Lit F H m := by
  obtain ⟨y,t,d⟩ := g
  exact ⟨y,t.mono u,d⟩

theorem lit_ground (s : Coherent F) (u : ¬VisibleRoot F) (l : m ≤ H) :
    Lit F H m ↔ Cap H m := by
  constructor
  · rintro ⟨y,t,d⟩
    have b : y ≤ H := by
      by_cases g : y=m
      · omega
      exact t.symm.starts g
    exact t.symm.carry ((visible_iff.mp u _ d).cap b)
  exact fun k => ⟨0,(link_zero.mpr k).symm,s.1⟩

theorem first_arrival (s : Coherent F) (h : Root m) (n : ¬Seen F m)
    (r : PrimeReach m) : ∃ H, Arrival F H m := by
  obtain ⟨B,k⟩ := reach_iff.mp r
  have can : ∃ t, Lit F t m := ⟨B,0,(link_zero.mpr k).symm,s.1⟩
  have t : m < Nat.find can := by
    by_contra! l
    obtain ⟨x,d,u⟩ := Nat.find_spec can
    have y : ∀ z, Link (Nat.find can) m z → z=m := by
      intro z p
      induction p with
      | stop => rfl
      | up f b _ ih => have := f.lt; omega
      | @down a b f _ _ ih =>
        subst a
        exact (h.2 ((split_iff h.1).mpr ⟨_,f⟩)).elim
    exact n ((y x d) ▸ u)
  exact ⟨_,t,Nat.find_min can (show Nat.find can-1 < Nat.find can by omega),Nat.find_spec can⟩

theorem Arrival.witness (h : Arrival F H m) :
    ¬Seen F H ∧ ∃ x y, Fall H x ∧ Fall H y ∧ Link (H-1) m x ∧ Lit F (H-1) y := by
  obtain ⟨l,k,z,d,u⟩ := h
  have i : Touch H m := Classical.byContradiction fun w => k ⟨z,fixed l d w,u⟩
  obtain ⟨x,e,t⟩ := i
  have b : ¬Seen F H := fun a => k ⟨x,t,a.child e⟩
  have v : z < H := by
    have s : z ≠ H := fun g => b (g ▸ u)
    by_cases a : z=m
    · omega
    have := d.symm.starts a
    omega
  have j : Touch H z := Classical.byContradiction fun w =>
    k ⟨z,(fixed v d.symm w).symm,u⟩
  obtain ⟨y,f,r⟩ := j
  exact ⟨b,x,y,e,f,t,z,r.symm,u⟩

theorem Arrival.failure (h : Arrival F H m) : ¬JoinAt H := by
  obtain ⟨_,x,y,e,f,t,k⟩ := h.witness
  intro j
  obtain ⟨z,d,r⟩ := j x y e f
  have := e.lt
  have := f.lt
  exact h.2.1 (k.carry ((t.trans (subpath (by omega) d)).trans
    (subpath (by omega) r).symm))

/-- Frozen obstruction separates repeated common sources from
a genuinely invisible first connection peak. -/
theorem conflict_modes (s : Coherent F) (v : ∀ x, PrimeReach x)
    (a : ¬BinaryGoldbach) :
    (∃ m, Root m ∧ ∀ᶠ n : ℕ in atTop, Ground (F n) ∧ Drain (F n) m) ∨
    (¬VisibleRoot F ∧ ∃ m H, Root m ∧ Arrival F H m ∧ ¬Seen F H ∧ ¬JoinAt H) := by
  by_cases g : VisibleRoot F
  · exact .inl ((fixed_fork s).mp g)
  rw [no_roots] at a
  push Not at a
  obtain ⟨m,h⟩ := a
  obtain ⟨H,t⟩ := first_arrival s h (fun k => g ⟨m,h,k⟩) (v _)
  exact .inr ⟨g,m,H,h,t,t.witness.1,t.failure⟩

end Xinghan.InfiniteRows

