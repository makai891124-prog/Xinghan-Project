import WaitCover

namespace Xinghan.GapLift
open PrimeStep PeakDescent Orbit Finset
open scoped Classical

variable {m B x y z : ℕ}

structure Solo (m : ℕ) : Prop where
  big : 2 < m
  fail : ¬Split m
  alone : ∀ k, 2 < k → ¬Split k → k = m

def Both (m x : ℕ) : Prop := Ground x ∧ Drain x m

def Opposite (m x y : ℕ) : Prop :=
  Ground x ∧ ¬Drain x m ∧ ¬Ground y ∧ Drain y m

theorem Solo.block (s : Solo m) : ¬Ground m := fun h => s.fail (h.split s.big)

theorem Solo.end_at (s : Solo m) (h : ¬Ground x) : Drain x m := by
  obtain ⟨k,d,hk,hs⟩ := stuck h
  rwa [s.alone _ hk hs] at d

theorem Solo.common (s : Solo m) :
    (∃ k, Drain x k ∧ Drain y k) ↔
      (Ground x ∧ Ground y) ∨ (Drain x m ∧ Drain y m) := by
  constructor
  · rintro ⟨k,h,g⟩
    by_cases hk : Ground k
    · exact Or.inl ⟨h.append hk,g.append hk⟩
    exact Or.inr ⟨h.append (s.end_at hk),g.append (s.end_at hk)⟩
  rintro (⟨a,b⟩|⟨a,b⟩)
  · exact ⟨0,a,b⟩
  exact ⟨m,a,b⟩

/-- Exact test at an arbitrary peak, including those after the first conflict. -/
theorem Solo.local_iff (s : Solo m) :
    ¬JoinAt z ↔ ∃ x y, Fall z x ∧ Fall z y ∧ Opposite m x y := by
  constructor
  · intro h
    by_contra n
    apply h
    intro x y f g
    rw [s.common]
    by_cases a : Ground x
    · by_cases b : Ground y
      · exact Or.inl ⟨a,b⟩
      by_cases c : Drain x m
      · exact Or.inr ⟨c,s.end_at b⟩
      exact (n ⟨x,y,f,g,a,c,b,s.end_at b⟩).elim
    by_cases b : Ground y
    · by_cases c : Drain y m
      · exact Or.inr ⟨s.end_at a,c⟩
      exact (n ⟨y,x,g,f,b,c,a,s.end_at a⟩).elim
    exact Or.inr ⟨s.end_at a,s.end_at b⟩
  rintro ⟨x,y,f,g,_,c,b,_⟩ j
  rcases s.common.mp (j _ _ f g) with t|t
  · exact b t.2
  exact c t.1

theorem Solo.conflict (s : Solo m) (h : ¬JoinAt z) : Both m z := by
  obtain ⟨x,y,f,g,a,_,_,b⟩ := s.local_iff.mp h
  exact ⟨.cons f a,.cons g b⟩

/-- A vertex has two terminal outcomes iff it is above an actual local failure. -/
theorem Solo.sources (s : Solo m) :
    Both m x ↔ ∃ r, Drain x r ∧ ¬JoinAt r := by
  constructor
  · induction x using Nat.strong_induction_on with
    | ind x ih =>
      rintro ⟨g,d⟩
      by_cases h : JoinAt x
      · cases d with
        | stop => exact (s.block g).elim
        | @cons _ v _ f dv =>
          cases g with
          | stop => have := f.lt; omega
          | @cons _ u _ e gu =>
            rcases s.common.mp (h _ _ e f) with a|a
            · obtain ⟨r,hr,j⟩ := ih v f.lt ⟨a.2,dv⟩
              exact ⟨r,.cons f hr,j⟩
            obtain ⟨r,hr,j⟩ := ih u e.lt ⟨gu,a.1⟩
            exact ⟨r,.cons e hr,j⟩
      exact ⟨x,.stop _,h⟩
  rintro ⟨r,d,h⟩
  obtain ⟨a,b⟩ := s.conflict h
  exact ⟨d.append a,d.append b⟩

theorem Solo.path_cases (s : Solo m) (h : Cap B x) : Ground x ∨ Meet B m := by
  induction h with
  | zero => exact Or.inl (.stop _)
  | up f _ _ ih => exact ih.imp_left fun g => .cons f g
  | @down u v f hu _ ih =>
    rcases ih with g|a
    · by_cases hv : Ground v
      · exact Or.inl hv
      exact Or.inr ⟨u,hu,g,.cons f (s.end_at hv)⟩
    exact Or.inr a

/-- At equal height an undirected path can be replaced by a single peak. -/
theorem Solo.replace (s : Solo m) : Cap B m ↔ Meet B m :=
  ⟨fun c => (s.path_cases c).resolve_left s.block, Meet.path⟩

theorem Solo.prefix (s : Solo m) (h : Cap B m) : ∀ x ≤ B, Cap B x := by
  intro x hx
  by_cases g : Ground x
  · exact g.cap hx
  exact (s.end_at g).backward hx h

theorem Solo.full_iff (s : Solo m) :
    (∀ x, PrimeReach x) ↔ ∃ z, ¬JoinAt z := by
  constructor
  · intro h
    obtain ⟨b,c⟩ := reach_iff.mp (h m)
    obtain ⟨r,_,a,d⟩ := s.replace.mp c
    obtain ⟨z,_,j⟩ := s.sources.mp ⟨a,d⟩
    exact ⟨z,j⟩
  rintro ⟨z,j⟩ x
  obtain ⟨a,d⟩ := s.conflict j
  have c : Cap (max x z) m := Meet.path ⟨z,le_max_right _ _,a,d⟩
  exact (s.prefix c x (le_max_left _ _)).ambient

theorem Solo.rigidity (s : Solo m) :
    ParallelogramRigidity ↔ ∃ z x y, Fall z x ∧ Fall z y ∧ Opposite m x y := by
  rw [rigidity_iff_reach,s.full_iff]
  exact exists_congr fun _ => s.local_iff

end Xinghan.GapLift

