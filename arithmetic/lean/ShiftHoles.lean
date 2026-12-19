import ShiftRelay
import SoloTerminal

namespace Xinghan.GapLift
open PrimeStep PeakDescent Orbit CutRange Finset
open scoped Classical

variable {m x : ℕ} {β C : ℝ}

def Gap (β C : ℝ) (x : ℕ) : Prop :=
  ¬Ground x ∧ ∀ t, Lift x (x+t) → C*(x:ℝ)^β < (t:ℝ)

theorem Gap.direct_block (a : Gap β C x) {q : ℕ} (u : (q:ℝ) ≤ C*(x:ℝ)^β) :
    ¬Shift x q := fun h => u.not_gt (a.2 q (direct h))

theorem Gap.simultaneous (a : Gap β C x) {p q t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (l : q ≤ p) (b : p+q=2*x)
    (g : 0<t) (u : (t:ℝ) ≤ C*(x:ℝ)^β) :
    ¬((p+t).Prime ∧ (q+t).Prime) := by
  rintro ⟨i,j⟩
  exact u.not_gt (a.2 _ (translate (lt_of_not_ge (mt baseGround a.1)) hp hq l b g i j))

theorem necessary (p : ∀ k, Plenty k) (f : FewBound) (no : ¬PrimeReach m)
    (hc : 0<C) (hb : 0≤β) (hu : β<558/641) : ∃ x, Gap β C x := by
  by_contra h
  have r : Relay β C := by
    intro x hx
    by_contra! k
    exact h ⟨x,hx,k⟩
  exact no (relay_full p f r hc hb hu m)

theorem Solo.bridge (s : Solo m) :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔ ¬PrimeReach m := by
  have n : ¬BinaryGoldbach := fun h => s.fail (h m s.big.le)
  rw [iff_false_intro n,false_iff,rigidity_iff_reach]
  constructor
  · intro a hm
    obtain ⟨B,h⟩ := reach_iff.mp hm
    exact a (fun x => (s.prefix (h.mono (le_max_left B x)) x (le_max_right _ _)).ambient)
  exact fun h all => h (all m)

theorem Solo.gap (s : Solo m) (p : ∀ k, Plenty k) (f : FewBound)
    (bridge : BinaryGoldbach ↔ ParallelogramRigidity)
    (hc : 0<C) (hb : 0≤β) (hu : β<558/641)
    {r : ℕ} (hr : Fall r m) :
    ∃ x, r ≤ x ∧ Split x ∧ Drain x m ∧ Gap β C x := by
  let K := C + r
  obtain ⟨x,n,a⟩ := necessary p f (s.bridge.mp bridge)
    (by unfold K;positivity : 0<K) hb hu
  have hg := s.end_at n
  have hx : 2 < x := lt_of_not_ge (mt baseGround n)
  have ho : 1 ≤ (x:ℝ)^β := Real.one_le_rpow (by exact_mod_cast (show 1≤x by omega)) hb
  have hk : (r:ℝ) ≤ K*(x:ℝ)^β := le_trans
    (by unfold K;linarith : (r:ℝ) ≤ K) (le_mul_of_one_le_right (by unfold K;positivity) ho)
  have hrx : r ≤ x := by
    by_contra! b
    have g : Lift x (x+(r-x)) := by
      rw [Nat.add_sub_of_le b.le]
      exact ⟨b,m,hg,hr⟩
    have s' : ((r-x:ℕ):ℝ) ≤ r := by exact_mod_cast Nat.sub_le r x
    exact (s'.trans hk).not_gt (a _ g)
  have hs : Split x := by
    by_contra hs
    have := s.alone _ hx hs
    have := hr.lt
    omega
  refine ⟨x,hrx,hs,hg,n,fun t h => ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (by unfold K; exact le_add_of_nonneg_right (by positivity) : C≤K) (by positivity)) (a t h)

/-- Infinitely many genuine pairs at a single difference are enough to
force simultaneous holes arbitrarily far out if the proposed bridge holds. -/
theorem Solo.high (s : Solo m) (p : ∀ k, Plenty k) (f : FewBound)
    (bridge : BinaryGoldbach ↔ ParallelogramRigidity)
    (hc : 0<C) (hb : 0≤β) (hu : β<558/641)
    (often : ∀ A, ∃ r, A < r ∧ Fall r m) :
    ∀ A, ∃ x, A < x ∧ Split x ∧ Drain x m ∧ Gap β C x := by
  intro A
  obtain ⟨r,l,e⟩ := often A
  obtain ⟨x,b,g⟩ := s.gap p f bridge hc hb hu e
  exact ⟨x,l.trans_le b,g⟩

end Xinghan.GapLift

#print axioms Xinghan.GapLift.Solo.high
#print axioms Xinghan.GapLift.Solo.local_iff
#print axioms Xinghan.GapLift.Solo.replace
#print axioms Xinghan.GapLift.relay_full
#print axioms Xinghan.GapLift.all_meet

