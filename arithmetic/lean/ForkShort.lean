import ForkScale

namespace Xinghan.ForkScale
open PrimeStep PeakDescent Hill CutRange HardCluster Finset Filter
open scoped Classical

/-- A short sum representation with a quantitative bound on imbalance. -/
noncomputable def near (h : ℕ → ℕ) (r : ℕ) :=
  (band (h r)).filter fun y => Ray r y ∧ y^3 < r^2

/-- Only a count of pairs, independent of reachability, is used here. -/
def Supply (h : ℕ → ℕ) :=
  ∀ e : ℕ → ℕ, CutRange.Small e → Typical (fun r => e (h r) < (near h r).card)

noncomputable def good (h : ℕ → ℕ) (r : ℕ) :=
  (near h r).filter (Route 6)

def Many (h : ℕ → ℕ) :=
  ∀ e : ℕ → ℕ, CutRange.Small e → Typical (fun r => e (h r) < (good h r).card)

/-- Uniformly many direct exits after discarding every bad child. -/
theorem many {h : ℕ → ℕ} (s : Supply h) (p : ∀ k, Plenty k) : Many h := by
  intro e he
  have t := s _ (he.add (six p))
  refine Small.mono t fun X => card_le_card ?_
  intro r hr
  simp only [failures,mem_filter] at hr ⊢
  refine ⟨hr.1,fun h' => hr.2 ?_⟩
  have inc : near h r ⊆ good h r ∪ exceptions (h r) := by
    intro y hy
    rcases em (Route 6 y) with a|a
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hy,a⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨(mem_filter.mp hy).1,a⟩))
  have := (card_le_card inc).trans (card_union_le _ _)
  omega

def Short (r : ℕ) := ∃ y, Ray r y ∧ Route 6 y ∧ y^3 < r^2

theorem short_typical {h : ℕ → ℕ} (t : Many h) : Typical Short := by
  refine Small.mono (t _ small_zero) fun X => card_le_card ?_
  intro r hr
  simp only [failures,mem_filter] at hr ⊢
  refine ⟨hr.1,fun e => hr.2 ?_⟩
  obtain ⟨y,hy⟩ := card_pos.mp e
  obtain ⟨hy,g⟩ := mem_filter.mp hy
  obtain ⟨_,f,z⟩ := mem_filter.mp hy
  exact ⟨y,f,g,z⟩

theorem short_low {r b : ℕ} (hr : Short r) (hb : b^3 ≤ r) : Low b r := by
  obtain ⟨y,e,d,l⟩ := hr
  have hp : 0 < r := by have := e.1; omega
  refine ⟨y,e,d,lt_of_not_ge ?_⟩
  intro h
  have le := Nat.pow_le_pow_left h 3
  rw [mul_pow] at le
  have ls := Nat.mul_lt_mul_of_pos_left l hp
  have u := Nat.mul_le_mul_right (y^3) hb
  rw [show r*r^2=r^3 by ring] at ls
  omega

theorem short_self {m r : ℕ} (hm : 2 < m) (hs : ¬Split m)
    (f : Ray r m) (hr : Short r) (g : r^2 ≤ m^3) : Witness m r := by
  obtain ⟨y,e,d,l⟩ := hr
  exact witness hm hs f e d (fun h => l.not_ge (g.trans (Nat.pow_le_pow_left (drains_le h) _)))

theorem short_child {m r a y : ℕ} (hm : 2 < m) (hs : ¬Split m) (ha : Rise m a)
    (f : Ray r m) (g : r^2 ≤ (a+3)^3) (e : Ray r y) (d : Route 6 y) (l : y^3 < r^2) :
    ¬ Drain y m := by
  have ne : y ≠ m := fun h => hs ((h ▸ d : Route 6 m).ground.split hm)
  exact fun u => l.not_ge (g.trans (Nat.pow_le_pow_left (ha.other hm f e ne u).1 3))

theorem short_conflict {m r a : ℕ} (hm : 2 < m) (hs : ¬Split m) (ha : Rise m a)
    (f : Ray r m) (hr : Short r) (g : r^2 ≤ (a+3)^3) : Witness m r := by
  obtain ⟨y,e,d,l⟩ := hr
  exact witness hm hs f e d (short_child hm hs ha f g e d l)

def CloseParent (r : ℕ) := ∃ m a, 2 < m ∧ ¬Split m ∧ Rise m a ∧ Ray r m ∧ r^2 ≤ (a+3)^3

theorem rare {h : ℕ → ℕ} (t : Many h) (g : Typical JoinAt) :
    Typical fun r => ¬CloseParent r := by
  refine Small.mono ((short_typical t).and g) fun X => card_le_card ?_
  intro r hr
  simp only [failures,mem_filter] at hr ⊢
  refine ⟨hr.1,fun u => hr.2 ?_⟩
  rintro ⟨m,a,hm,hs,ha,f,l⟩
  exact (short_conflict hm hs ha f u.1 l).2.2.2.2 u.2

end Xinghan.ForkScale

