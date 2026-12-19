import HillRise
import HardAvoid

namespace Xinghan.ForkScale
open PrimeStep PeakDescent Hill CutRange HardCluster Finset Filter
open scoped Classical

/-- The first edge has a prescribed large scale drop. -/
def Low (b r : ℕ) := ∃ y, Ray r y ∧ Route 6 y ∧ b*y < r

/-- A locally incompatible peak that is itself connected to zero. -/
def Witness (m r : ℕ) :=
  Ray r m ∧ Route 7 r ∧ Cap r m ∧ Exit m r ∧ ¬JoinAt r

private theorem fall {r m : ℕ} (h : Ray r m) : Fall r m :=
  (ray_iff (by have := h.1; omega)).mp h

theorem witness {m r y : ℕ} (hm : 2 < m) (hs : ¬Split m)
    (h : Ray r m) (g : Ray r y) (hy : Route 6 y) (hn : ¬Drain y m) :
    Witness m r := by
  have a := fall h
  have b := fall g
  have path := Route.next b hy
  refine ⟨h,path,.down a le_rfl (path.ground.cap le_rfl),⟨m,y,a,b,.stop m,hn⟩,?_⟩
  intro j
  obtain ⟨_,u,v⟩ := j m y a b
  cases u with
  | stop => exact hn v
  | cons e _ => exact terminal hm hs _ e

theorem low_conflict {m a b r : ℕ} (hm : 2 < m) (hs : ¬Split m)
    (ha : Rise m a) (h : Ray r m) (small : Low b r) (height : r ≤ b*(a+3)) :
    Witness m r := by
  obtain ⟨y,g,hy,le⟩ := small
  have hn : y ≠ m := by
    rintro rfl
    exact hs (hy.ground.split hm)
  apply witness hm hs h g hy
  intro d
  exact le.not_ge (height.trans (Nat.mul_le_mul_left _ (ha.other hm h g hn d).1))

theorem low_conflict_self {m b r : ℕ} (hm : 2 < m) (hs : ¬Split m)
    (h : Ray r m) (small : Low b r) (height : r ≤ b*m) :
    Witness m r := by
  obtain ⟨y,g,hy,le⟩ := small
  exact witness hm hs h g hy fun d =>
    le.not_ge (height.trans (Nat.mul_le_mul_left _ (drains_le d)))

/-- A single exceptional set works simultaneously for *all* possible sinks,
including those with very large least offset. -/
noncomputable def missed (b : ℕ → ℕ) (X : ℕ) :=
  (band X).filter fun r => ∃ m a, 2 < m ∧ ¬Split m ∧ Rise m a ∧
    r ≤ b r * (a+3) ∧ Ray r m ∧ ¬Witness m r

theorem thin_misses {b : ℕ → ℕ} (h : Typical fun r => Low (b r) r) :
    Small (fun X => (missed b X).card) := by
  refine Small.mono h fun X => card_le_card ?_
  intro r hr
  obtain ⟨g,m,a,hm,hs,ha,le,f,n⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨g,fun u => n (low_conflict hm hs ha f u le)⟩

noncomputable def parents (b : ℕ → ℕ) (X : ℕ) :=
  (band X).filter fun r => ∃ m a, 2 < m ∧ ¬Split m ∧ Rise m a ∧
    r ≤ b r * (a+3) ∧ Ray r m

theorem thin_parents {b : ℕ → ℕ} (h : Typical fun r => Low (b r) r)
    (g : Typical JoinAt) : Small (fun X => (parents b X).card) := by
  refine Small.mono (h.and g) fun X => card_le_card ?_
  intro r hr
  obtain ⟨u,m,a,hm,hs,ha,le,f⟩ := mem_filter.mp hr
  simp only [failures,mem_filter]
  exact ⟨u,fun w => (low_conflict hm hs ha f w.1 le).2.2.2.2 w.2⟩

/-- A witness reached in the very first upper layer identifies the exact
height of undirected access as well as the first escape. -/
theorem first_at_top {m a b : ℕ} (hm : 2 < m) (hs : ¬Split m)
    (ha : Rise m a) (small : Low b a) (hb : 1 ≤ b) :
    First m a ∧ ¬JoinAt a ∧ ∀ B, Cap B m ↔ a ≤ B := by
  have h : a ≤ b*(a+3) := le_trans (by omega : a ≤ a+3) (Nat.le_mul_of_pos_left _ hb)
  have ⟨_,_,cap,exit,join⟩ := low_conflict hm hs ha ha.edge small h
  have first : First m a := by
    refine ⟨exit,?_⟩
    rintro r hr ⟨u,_,e,_,d,_⟩
    have d' := Drain.cons e d
    have ne := (drains_le d).trans_lt e.lt
    rcases ha.floor hm d' with i|i <;> omega
  exact ⟨first,join,fun _ => ⟨fun c => le_of_not_gt fun t => first.delay hm hs _ t c,cap.mono⟩⟩

end Xinghan.ForkScale

