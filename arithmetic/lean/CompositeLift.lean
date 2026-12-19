import LocalLift
namespace Xinghan.RoughLift
open Surgery PrimeStep CutRange HardCluster Filter Finset
open scoped Classical

def Bad (a b q : ℕ) := Rough a b q ∧ ¬q.Prime ∧ ∃ u ≤ q, ¬Join (insertOne q) u

def Many (V : ℕ → Prop) : Prop :=
  ∃ c : ℕ, ∀ᶠ X : ℕ in atTop, X ≤ Surgery.mass V X * (Nat.log 2 X)^2 * c

def Candidate (a b m q : ℕ) := m ≤ q ∧ Gate a b m (q-m)

/-- A finite witness is preserved by every edit above twice its height. -/
theorem reflect {r y q : ℕ} (d : Drop (insertOne q) r y) (big : 2*r < q) :
    Drop Nat.Prime r y := by
  induction d with
  | stop => exact .stop _
  | step e _ ih =>
    have t := descend_lt e
    refine .step ?_ (ih (by omega))
    rcases e with f|⟨k,p,g⟩
    · exact .inl f
    exact .inr ⟨k,p.resolve_right (by omega),g.resolve_right (by omega)⟩

theorem preserve {r q : ℕ} (big : 2*r < q) (j : Join (insertOne q) r) :
    Join Nat.Prime r := by
  have sub (y) : Edge Nat.Prime r y → Edge (insertOne q) r y := by
    rintro (f|⟨k,p,g⟩)
    · exact .inl f
    exact .inr ⟨k,.inl p,.inl g⟩
  intro x y ex ey
  obtain ⟨z,d,t⟩ := j x y (sub _ ex) (sub _ ey)
  have := descend_lt ex
  have := descend_lt ey
  exact ⟨z,reflect d (by omega),reflect t (by omega)⟩

theorem residual {V W T : ℕ → Prop} (mv : Many V) (t : Typical T)
    (h : ∀ᶠ X : ℕ in atTop, ∀ q ∈ band X, V q → T q → W q) : Many W := by
  obtain ⟨c,hc⟩ := mv
  refine ⟨2*c,?_⟩
  filter_upwards [hc,t 3,h,eventually_ge_atTop (2^(2*c):ℕ)] with X v f j k
  have ct : Surgery.mass V X ≤ Surgery.mass W X + (failures T X).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro q hq
    obtain ⟨g,l⟩ := mem_filter.mp hq
    by_cases u : T q
    · exact mem_union_left _ (mem_filter.mpr ⟨g,j q g l u⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨g,u⟩)
  have hl : 2*c ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) k
  have bound := lt_of_le_of_lt
    (Nat.mul_le_mul_left ((failures T X).card * (Nat.log 2 X)^2) hl)
    (show (failures T X).card * (Nat.log 2 X)^2 * Nat.log 2 X < X from by
      rw [mul_assoc,← pow_succ]; exact f)
  have m := Nat.mul_le_mul_right c (Nat.mul_le_mul_right ((Nat.log 2 X)^2) ct)
  rw [add_mul,add_mul] at m
  rw [mul_left_comm _ 2 c] at bound ⊢
  omega

theorem quantitative {a b : ℕ}
    (fixed : ∀ m, Many (Candidate a b m))
    (composites : Many (fun q => Rough a b q ∧ ¬q.Prime))
    (z : ∀ m, Typical (fun q => Drop Nat.Prime (q-m) 0))
    (no : ¬∀ m, 2 < m → Split m) : Many (Bad a b) := by
  by_cases j : ∀ u, Join Nat.Prime u
  · push Not at no
    obtain ⟨m,h,w⟩ := no
    refine residual (fixed m) (z m) (Eventually.of_forall ?_)
    intro X q _ g t
    obtain ⟨i,k⟩ := g
    obtain ⟨u,l,_,f⟩ := point h w k t
    rw [Nat.sub_add_cancel i] at f
    have r := k.2.2
    rw [Nat.sub_add_cancel i] at r
    refine ⟨r,?_,u,by omega,f⟩
    intro p
    have eq : insertOne q = Nat.Prime := by
      funext x
      exact propext ⟨fun e => e.elim id (fun y => y.symm ▸ p),fun e => .inl e⟩
    rw [eq] at f
    exact f (j u)
  push Not at j
  obtain ⟨u,v⟩ := j
  refine residual composites (z 0) ?_
  filter_upwards [eventually_ge_atTop (2*u+1)] with X k q g f _
  have := (mem_Ico.mp g).1
  exact ⟨f.1,f.2,u,by omega,fun y => v (preserve (by omega) y)⟩

theorem composite_criterion {a b : ℕ}
    (fixed : ∀ m, Many (Candidate a b m))
    (composites : Many (fun q => Rough a b q ∧ ¬q.Prime))
    (z : ∀ m, Typical (fun q => Drop Nat.Prime (q-m) 0)) :
    (∀ m, 2 < m → Split m) ↔ ¬Many (Bad a b) := by
  constructor
  · rintro gb ⟨c,hc⟩
    obtain ⟨X,h,k⟩ := (hc.and (eventually_ge_atTop 1)).exists
    have e : Surgery.mass (Bad a b) X = 0 := by
      unfold Surgery.mass
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro q g
      simp only [mem_filter] at g
      obtain ⟨_,_,_,u,_,f⟩ := g
      exact f (full gb q u)
    rw [e,zero_mul,zero_mul] at h
    omega
  intro v
  by_contra fail
  exact v (quantitative fixed composites z fail)
end Xinghan.RoughLift
