import RowGaps
import RowBudget

namespace Xinghan.PrimeRows
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate Finset
open scoped Classical

variable {p q r m x y a b t N : ℕ}

def Fresh (p x : ℕ) : Prop := 2 < x ∧ ¬Prior p (2*x)
def Exit (p x : ℕ) : Prop := ∃ y ≤ p, Incident x y ∧ ¬Fresh p y
def Visible (p n : ℕ) : Prop := n ≤ 4 ∨ Prior p n

/-- The entire test uses only primes below 2p. -/
def Probe (p x : ℕ) : Prop :=
  ∃ a b : ℕ, 3 ≤ b ∧ b ≤ a ∧ p ≤ a ∧ a < 2*p ∧ a+b ≤ 2*p ∧ a.Prime ∧ b.Prime ∧
    ((2*x=a+b ∧ Visible p (a-b)) ∨ (2*x=a-b ∧ Visible p (a+b)))

theorem visible_iff : Visible p (2*x) ↔ ¬Fresh p x := by
  unfold Fresh Visible
  rw [show 2*x ≤ 4 ↔ ¬2<x by omega]
  tauto

theorem probe_iff (h : Fresh p x) (u : x ≤ p) : Probe p x ↔ Exit p x := by
  constructor
  · rintro ⟨a,b,l,o,_,_,g,k,j,t⟩
    have oa := k.eq_two_or_odd.resolve_left (by omega)
    have ob := j.eq_two_or_odd.resolve_left (by omega)
    have e := (ray_iff (by omega : 2 < (a+b)/2)).mpr (Fall.pair a b k j o oa ob)
    rcases t with ⟨t,f⟩|⟨t,f⟩
    · rw [show x=(a+b)/2 by omega]
      rw [show a-b=2*((a-b)/2) by omega,visible_iff] at f
      exact ⟨_,by omega,.inl e,f⟩
    rw [show x=(a-b)/2 by omega]
    rw [show a+b=2*((a+b)/2) by omega,visible_iff] at f
    exact ⟨_,by omega,.inr e,f⟩
  rintro ⟨y,v,i,f⟩
  have k : p ≤ x+y := le_of_not_gt fun d => h.2 (prior_iff.mpr ⟨y,i,d⟩)
  rw [←visible_iff] at f
  rcases i with ⟨l,a,b⟩|⟨l,a,b⟩
  · exact ⟨x+y,x-y,by omega,by omega,k,by omega,by omega,a,b,
      .inl ⟨by omega,by rwa [show x+y-(x-y)=2*y by omega]⟩⟩
  exact ⟨y+x,y-x,by omega,by omega,by omega,by omega,by omega,a,b,
    .inr ⟨by omega,by rwa [show y+x+(y-x)=2*y by omega]⟩⟩

theorem escape (h : Birth r m) :
    ¬Trapped r m ↔ ∃ x, Link (r+m) m x ∧ Fresh (r+m) x ∧ Probe (r+m) x := by
  constructor
  · intro n
    by_contra bad
    have step : ∀ x y, Link (r+m) m x → Fresh (r+m) x → Incident x y →
        x ≤ r+m → y ≤ r+m → Fresh (r+m) y := by
      intro x y l u e w v
      exact Classical.byContradiction fun k =>
        bad ⟨x,l,u,(probe_iff u w).mpr ⟨y,v,e,k⟩⟩
    apply n
    refine ⟨h,?_⟩
    intro z l
    change Fresh (r+m) z
    induction l with
    | stop => exact ⟨h.1.1,h.1.2.2⟩
    | @up a b f v l ih =>
      have := f.lt
      exact step b a l ih (.inr ((ray_iff (ih.1.trans f.lt)).mpr f)) (by omega) v
    | @down a b f v l ih =>
      exact step a b l ih (.inl ((ray_iff ih.1).mpr f)) v (f.lt.le.trans v)
  rintro ⟨x,l,u,k⟩ t
  have w : x ≤ r+m := by
    by_cases j : x=m
    · omega
    exact l.symm.starts j
  obtain ⟨y,v,e,n⟩ := (probe_iff u w).mp k
  apply n
  rcases e with i|i
  · exact t.2 _ (.down (edge i) w l)
  exact t.2 _ (.up (edge i) v l)

theorem one_probe
    (a : ∀ r m, Birth r m → Probe (r+m) r ∨ Probe (r+m) m) :
    ∀ r m, ¬Trapped r m := by
  intro r m h
  apply (escape h.1).mpr _ h
  rcases a r m h.1 with k|k
  · have f := edge h.1.1.2.1
    exact ⟨r,.up f (by omega) .stop,⟨h.1.1.1.trans f.lt,h.1.2⟩,k⟩
  exact ⟨m,.stop,⟨h.1.1.1,h.1.1.2.2⟩,k⟩

theorem probe_bridge
    (a : ∀ r m, Birth r m → Probe (r+m) r ∨ Probe (r+m) m) :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔
      (DoubleFailure ∨ SingleFailure → Isolated) := by
  have n : ¬Stalled := by
    rintro ⟨r,m,h,_⟩
    exact one_probe a r m h
  rw [reduced]
  tauto

end Xinghan.PrimeRows

#print axioms Xinghan.PrimeRows.Incident.flip
#print axioms Xinghan.PrimeRows.Incident.row
#print axioms Xinghan.PrimeRows.Incident.lift
#print axioms Xinghan.PrimeRows.prior_iff
#print axioms Xinghan.PrimeRows.matching
#print axioms Xinghan.PrimeRows.edge
#print axioms Xinghan.PrimeRows.first_iff
#print axioms Xinghan.PrimeRows.First.root
#print axioms Xinghan.PrimeRows.First.unique
#print axioms Xinghan.PrimeRows.prior_upper
#print axioms Xinghan.PrimeRows.birth_iff
#print axioms Xinghan.PrimeRows.Birth.unique
#print axioms Xinghan.PrimeRows.isolated
#print axioms Xinghan.PrimeRows.root_options
#print axioms Xinghan.PrimeRows.Immediate.conflict
#print axioms Xinghan.PrimeRows.Immediate.dies
#print axioms Xinghan.PrimeRows.Trapped.delay
#print axioms Xinghan.PrimeRows.Trapped.small
#print axioms Xinghan.PrimeRows.Trapped.nochild
#print axioms Xinghan.PrimeRows.Trapped.noparent
#print axioms Xinghan.PrimeRows.contract
#print axioms Xinghan.PrimeRows.no_traps
#print axioms Xinghan.PrimeRows.split_cap
#print axioms Xinghan.PrimeRows.no_traps_iff
#print axioms Xinghan.PrimeRows.covered
#print axioms Xinghan.PrimeRows.every_split
#print axioms Xinghan.PrimeRows.reduced
#print axioms Xinghan.PrimeRows.no_hidden
#print axioms Xinghan.PrimeRows.direct_release
#print axioms Xinghan.PrimeRows.same_rank
#print axioms Xinghan.PrimeRows.old_sum
#print axioms Xinghan.PrimeRows.upper_iff
#print axioms Xinghan.PrimeRows.lower_iff
#print axioms Xinghan.PrimeRows.gaps
#print axioms Xinghan.PrimeRows.at_first
#print axioms Xinghan.PrimeRows.forbidden
#print axioms Xinghan.PrimeRows.reflected
#print axioms Xinghan.PrimeRows.mod_three
#print axioms Xinghan.PrimeRows.Inside.unique
#print axioms Xinghan.PrimeRows.Inside.outer
#print axioms Xinghan.PrimeRows.Inside.root
#print axioms Xinghan.PrimeRows.Inside.parent
#print axioms Xinghan.PrimeRows.Inside.child
#print axioms Xinghan.PrimeRows.anchor
#print axioms Xinghan.PrimeRows.sibling
#print axioms Xinghan.PrimeRows.Slice.inj
#print axioms Xinghan.PrimeRows.Slice.subset
#print axioms Xinghan.PrimeRows.Slice.card
#print axioms Xinghan.PrimeRows.Slice.energy
#print axioms Xinghan.PrimeRows.Slice.independent
#print axioms Xinghan.PrimeRows.visible_iff
#print axioms Xinghan.PrimeRows.probe_iff
#print axioms Xinghan.PrimeRows.escape
#print axioms Xinghan.PrimeRows.one_probe
#print axioms Xinghan.PrimeRows.probe_bridge

