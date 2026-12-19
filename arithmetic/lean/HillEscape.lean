import PeakDescentTone

namespace Xinghan.Hill
open PrimeStep PeakDescent Finset
open scoped Classical

/-- A descending branch with m as a possible endpoint and another
from which m can no longer be reached by descent. -/
def Exit (m r : ℕ) := ∃ u v, Fall r u ∧ Fall r v ∧ Drain u m ∧ ¬Drain v m

def First (m r : ℕ) := Exit m r ∧ ∀ t < r, ¬Exit m t

noncomputable def basin (m r : ℕ) := (range r).filter fun z => Drain z m

theorem mem_basin {m r z : ℕ} : z ∈ basin m r ↔ z < r ∧ Drain z m := by
  simp [basin]

theorem terminal {m : ℕ} (hm : 2 < m) (hs : ¬Split m) : Terminal m :=
  fun y e => hs ((split_iff hm).mpr ⟨y,e⟩)

theorem below {m x y : ℕ} (ht : Terminal m) (he : ¬Exit m x)
    (e : Fall x y) : Drain x m ↔ Drain y m := by
  refine ⟨fun d => ?_, fun h => .cons e h⟩
  cases d with
  | stop => exact (ht _ e).elim
  | cons f g => exact by_contra fun h => he ⟨_,_,f,e,g,h⟩

/-- Applies to the specified terminal m, regardless of any earlier
collisions between other terminal vertices. -/
theorem must_exit {m B : ℕ} (hm : 2 < m) (hs : ¬Split m) (h : Cap B m) :
    ∃ r ≤ B, Exit m r := by
  by_contra! no
  have stop : ∀ x, Cap B x → ¬ Drain x m := by
    intro x p
    induction p with
    | zero => exact fun d => by have := drains_le d; omega
    | up e b _ ih => exact fun d => ih ((below (terminal hm hs) (no _ b) e).mp d)
    | down e _ _ ih => exact fun d => ih (.cons e d)
  exact stop m h (.stop m)

theorem first_bounded {m B : ℕ} (hm : 2 < m) (hs : ¬Split m) (h : Cap B m) :
    ∃ r ≤ B, First m r := by
  obtain ⟨r,hr,ex⟩ := must_exit hm hs h
  have g : ∃ t, Exit m t := ⟨r,ex⟩
  exact ⟨Nat.find g,(Nat.find_min' g ex).trans hr,Nat.find_spec g,
    fun _ ht => Nat.find_min g ht⟩

theorem first_per_sink {m : ℕ} (hm : 2 < m) (hs : ¬Split m) (h : PrimeReach m) :
    ∃ r, First m r := by
  obtain ⟨B,hB⟩ := reach_iff.mp h
  obtain ⟨r,_,hr⟩ := first_bounded hm hs hB
  exact ⟨r,hr⟩

theorem Exit.gt {m r : ℕ} (e : Exit m r) : m < r := by
  obtain ⟨u,_,f,_,d,_⟩ := e
  exact lt_of_le_of_lt (drains_le d) f.lt

theorem First.cut {m r : ℕ} (e : First m r) (hm : 2 < m) (hs : ¬Split m) :
    Cut r (basin m r) := by
  constructor
  · intro x hx
    obtain ⟨h,d⟩ := mem_basin.mp hx
    exact ⟨hm.trans_le (drains_le d),h⟩
  · intro a ha b h
    have f := (ray_iff (by have := h.1; omega)).mp h
    rw [mem_basin,mem_basin,and_iff_right ha,and_iff_right (f.lt.trans ha)]
    exact below (terminal hm hs) (e.2 a ha) f

theorem First.breach {m r : ℕ} (e : First m r) (hm : 2 < m) :
    ∃ u v, Cross r (basin m r) u v := by
  have hr := hm.trans e.1.gt
  obtain ⟨u,v,f,g,d,n⟩ := e.1
  apply consecutive ((ray_iff hr).mpr f) ((ray_iff hr).mpr g)
  exact fun w => n (mem_basin.mp (w.mp (mem_basin.mpr ⟨f.lt,d⟩))).2

theorem First.no_join {m r : ℕ} (e : First m r) (hm : 2 < m) (hs : ¬Split m) :
    ¬JoinAt r := by
  obtain ⟨u,v,c⟩ := e.breach hm
  exact Breach.not_join ⟨_,u,v,e.cut hm hs,c⟩

theorem First.delay {m r : ℕ} (e : First m r) (hm : 2 < m) (hs : ¬Split m) :
    ∀ B < r, ¬Cap B m := by
  intro B hb hc
  obtain ⟨t,hx,u⟩ := must_exit hm hs hc
  exact e.2 t (hx.trans_lt hb) u

/-- At this first exit, m becomes reachable in the same height budget
whenever the outside child already has a descending path to zero. -/
theorem first_exact {m r u v : ℕ} (e : First m r) (hm : 2 < m) (hs : ¬Split m)
    (f : Fall r u) (g : Fall r v) (d : Drain u m) (gv : Ground v) :
    ∀ B, Cap B m ↔ r ≤ B := by
  intro B
  refine ⟨fun h => le_of_not_gt fun l => e.delay hm hs B l h,fun h => ?_⟩
  exact d.forward (.down f h (.up g h (gv.cap (g.lt.le.trans h))))

/-- Under global reach, eliminating the very first departure from
each individual sink is logically exact. -/
theorem exact_per_sink :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔
    ((∀ n, PrimeReach n) → ∀ m : ℕ, 2 < m → ¬Split m → ∀ r, First m r → JoinAt r) := by
  rw [bridge_residual]
  refine ⟨fun h g m k s => (s (h g m k.le)).elim,?_⟩
  intro h g m k
  rcases k.eq_or_lt with e|l
  · exact ⟨2,2,Nat.prime_two,Nat.prime_two,le_rfl,by omega⟩
  by_contra s
  obtain ⟨r,hr⟩ := first_per_sink l s (g m)
  exact hr.no_join l s (h g m l s r hr)

end Xinghan.Hill
