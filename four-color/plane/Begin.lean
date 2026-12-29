import Forest

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {D : Type} [Fintype D] {G : Hypermap D} {b : D → Bool}


def turnBit (v : Bool) : Digit := if v then 1 else 2

lemma bit_live : ∀ t, turnBit t ≠ 0 := by decide
lemma bit_opp : ∀ t, turnBit (true ^^ t) = -turnBit t := by decide

def seed (G : Hypermap D) (b k : D → Bool) (x : D) : Digit :=
  if free G b x then turnBit (k x) else 0

omit [Fintype D] in
lemma seed_iff (G : Hypermap D) (b k : D → Bool) (x : D) :
    seed G b k x ≠ 0 ↔ free G b x := by
  unfold seed
  by_cases hf : free G b x
  · rw [ite_eq_left hf]
    exact iff_of_true (bit_live _) hf
  · simp [hf]

theorem seed_flux (h : G.Plain) (k : D → Bool) (hc : ∀ x, k (G.node x) = k x)
    (ht : ∀ x, free G b x → k (G.edge x) = (true ^^ k x)) : Flux G b (seed G b k) := by
  constructor
  · intro x
    have he : free G b (G.edge x) ↔ free G b x := by
      unfold free
      rw [G.plain_eq h,and_comm]
    by_cases ha : free G b x
    · unfold seed
      rw [ite_eq_left (he.mpr ha),ite_eq_left ha,ht x ha,bit_opp]
    · simp [seed,he,ha]
  · intro x
    rw [← not_iff_not,← ne_eq,seed_iff]
    simp [free]
  · intro x hx hy
    have ha := (seed_iff _ _ _ _).mp hx
    have hb := (seed_iff _ _ _ _).mp hy
    unfold seed
    rw [ite_eq_left hb,ite_eq_left ha,hc]

theorem first_flux (hp : G.Planar) (h : G.Plain) (ht : Spans G b) :
    ∃ u, Flux G b u := by
  obtain ⟨k,hk,he⟩ := forest_assignment hp h ht (fun _ => true) (fun _ => rfl)
  exact ⟨_,seed_flux h k hk he⟩

/-- Unconditional starting point. This applies to every finite bridgeless
    plane plain map, with no size, connectivity or cubicity condition. -/
theorem first_placement (hg : G.PlanarBridgeless) (h : G.Plain) :
    ∃ b u, Pins G b ∧ Spans G b ∧ Flux G b u := by
  obtain ⟨b,hb,ht⟩ := spanning_pins h hg.bridgeless
  obtain ⟨u,hu⟩ := first_flux hg.planar h ht
  exact ⟨b,u,hb,ht,hu⟩

/-- The errors of a nonvanishing sign field can all be isolated:
    no two charged faces share an edge. -/
theorem isolated_errors (hg : G.PlanarBridgeless) (h : G.PlainCubic) :
    ∃ z, Arrows G z ∧ ∀ x, charge G.face z x ≠ 0 → charge G.face z (G.edge x) = 0 := by
  obtain ⟨b,u,hb,_,hu⟩ := first_placement hg h.plain
  refine ⟨_,hu.arrows hb h.cubic,?_⟩
  intro x
  rw [pin_charge hb hu h.plain,pin_charge hb hu h.plain]
  split
  next h => rw [hb.apart _ h]; exact fun _ => rfl
  next => exact fun h => (h rfl).elim

/-- The remaining problem allows both the marks and the arrows to change. -/
def BalanceGoal : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] (H : Hypermap E),
  H.PlanarBridgeless → H.PlainCubic →
   ∃ b u, Pins H b ∧ Flux H b u ∧ Balanced H b u

theorem goal_iff : BalanceGoal ↔ SignGoal := by
  constructor
  · intro sol E _ _ H hg h
    exact (signs_iff hg.planar h).mpr ((pin_iff hg.planar h).mpr (sol H hg h))
  · intro sol E _ _ H hg h
    exact (pin_iff hg.planar h).mp ((signs_iff hg.planar h).mp (sol H hg h))

theorem real_plane_of_balance (solution : BalanceGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (goal_iff.mp solution)

end Xinghan.Plane
