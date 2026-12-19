import PeakMerges

namespace Xinghan.Absorb
open PrimeStep PeakDescent Orbit Finset
open scoped Classical
variable {B x y z m n r : ℕ}

def Stable (B : ℕ) :=
  ∀ x ≤ B, ∀ y, Fall x y → ∀ t, Terminal t → Drain x t → Drain y t

theorem propagate (h : Stable B) (p : Link B x y) (a : Terminal m)
    (d : Drain x m) : Drain y m := by
  induction p with
  | stop => exact d
  | up f _ _ ih => exact .cons f ih
  | down f b _ ih => exact h _ b _ f _ a ih

theorem stable (h : ∀ r ≤ B, ¬Merge r) : Stable B := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hx y e t a d
    cases d with
    | stop => exact (a y e).elim
    | @cons _ u _ f p =>
      have v : Link (x-1) u y := Classical.byContradiction fun c =>
        h x hx ⟨u,y,f,e,c⟩
      have k : Stable (x-1) := by
        intro r hr
        have := e.lt
        exact ih r (by omega) (by omega)
      exact propagate k v a p

theorem confluence : (∀ r ≤ B, JoinAt r) ↔ ∀ r ≤ B, ¬Merge r := by
  constructor
  · exact fun h r hr e => e.fails (h r hr)
  intro h r hr u v f g
  obtain ⟨m,d,a⟩ := terminal_path r
  exact ⟨m,stable h r hr u f m a d,stable h r hr v g m a d⟩

theorem first (h : ¬JoinAt r) (p : ∀ i < r, JoinAt i) : Merge r := by
  by_contra e
  refine h ((confluence (B:=r)).mpr ?_ r le_rfl)
  intro i hi
  rcases hi.eq_or_lt with z|z
  · rwa [z]
  exact fun k => k.fails (p _ z)

theorem no_roots : BinaryGoldbach ↔ ∀ m, ¬Root m := by
  constructor
  · exact fun h m u => u.2 (h m u.1.le)
  intro h m hm
  rcases hm.eq_or_lt with z|z
  · subst m
    exact ⟨2,2,Nat.prime_two,Nat.prime_two,le_rfl,rfl⟩
  exact Classical.byContradiction fun e => h m ⟨z,e⟩

theorem bridge :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔
      ((∃ r, Merge r) → ∃ m, Immortal m) := by
  rw [rigidity_iff_reach,full,no_roots]
  constructor
  · rintro e ⟨r,l⟩
    obtain ⟨m,d⟩ := merge_iff.mp l
    by_contra! n
    exact e.mpr n m d.root
  intro h
  refine ⟨fun u m t => u m t.1,?_⟩
  intro n m a
  have d : ∃ r, Death r m := Classical.byContradiction fun f =>
    n m ⟨a,fun r e => f ⟨r,e⟩⟩
  obtain ⟨r,g⟩ := d
  obtain ⟨k,u⟩ := h ⟨r,merge_iff.mpr ⟨m,g⟩⟩
  exact n k u

end Xinghan.Absorb

