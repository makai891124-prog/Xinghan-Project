import Std

/-!
A four-state experiment on metric calibration.
Lengths are exact natural numbers of ticks. Varying the tick size allows any
rational diagonal-to-edge ratio in (0, 2]. No ambient Euclidean geometry
or graph shortest-path axiom is assumed.
-/
namespace SquareMetric

abbrev V := Bool × Bool
abbrev Reading := V → V → Nat

def origin : V := (false, false)
def east   : V := (true, false)
def north  : V := (false, true)
def far    : V := (true, true)

/-- Flip either, both or neither bit, as indicated by a mask. -/
def flip (mask x : V) : V := (mask.1 ^^ x.1, mask.2 ^^ x.2)
def swap (x : V) : V := (x.2, x.1)

structure Invariant (d : Reading) : Prop where
  translate : ∀ mask x y, d (flip mask x) (flip mask y) = d x y
  permute : ∀ x y, d (swap x) (swap y) = d x y

/-- Non-negativity is built into the codomain. -/
structure IsMetric (d : Reading) : Prop where
  zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

def cost (a b : Nat) : V → Nat
  | (false, false) => 0
  | (true, true) => b
  | _ => a

def dist (a b : Nat) (x y : V) : Nat := cost a b (flip x y)

theorem flip_self (x : V) : flip x x = origin := by
  rcases x with ⟨x₁, x₂⟩
  cases x₁ <;> cases x₂ <;> rfl

theorem flip_flip (m x y : V) : flip (flip m x) (flip m y) = flip x y := by
  rcases m with ⟨m₁, m₂⟩
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  cases m₁ <;> cases m₂ <;> cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> rfl

theorem invariant_dist (a b : Nat) : Invariant (dist a b) := by
  constructor
  · intro m x y
    unfold dist
    rw [flip_flip]
  · rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> rfl

/-- Symmetries reduce the table to two independent off-diagonal readings. -/
theorem normal_form {d : Reading} (hi : Invariant d) (hz : d origin origin = 0) :
    d = dist (d origin east) (d origin far) := by
  have hn : d origin north = d origin east := hi.permute origin east
  funext x y
  unfold dist
  rw [← hi.translate x x y, flip_self]
  rcases flip x y with ⟨u, v⟩
  cases u <;> cases v
  · exact hz
  · exact hn
  · rfl
  · rfl

theorem cost_triangle {a b : Nat} (h : b ≤ a + a) (x y : V) :
    cost a b (flip x y) ≤ cost a b x + cost a b y := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> simp [flip, cost] <;> omega

theorem metric_dist {a b : Nat} (ha : 0 < a) (hb : 0 < b) (h : b ≤ a + a) :
    IsMetric (dist a b) := by
  constructor
  · rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
      simp [dist, cost, flip, Nat.ne_of_gt ha, Nat.ne_of_gt hb]
  · rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> rfl
  · intro x y z
    have t := cost_triangle h (flip y x) (flip y z)
    rw [flip_flip] at t
    have hy : flip y x = flip x y := by
      rcases x with ⟨x₁, x₂⟩
      rcases y with ⟨y₁, y₂⟩
      cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> rfl
    rw [hy] at t
    exact t

/-- Classification with calibration on the edge and diagonal. -/
theorem classify (d : Reading) (a b : Nat) :
    (Invariant d ∧ IsMetric d ∧ d origin east = a ∧ d origin far = b) ↔
      (d = dist a b ∧ 0 < a ∧ 0 < b ∧ b ≤ a + a) := by
  constructor
  · rintro ⟨hi, hm, rfl, rfl⟩
    have nf := normal_form hi ((hm.zero origin origin).mpr rfl)
    refine ⟨nf, Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_, ?_⟩
    · exact fun e => (by decide : origin ≠ east) ((hm.zero origin east).mp e)
    · exact fun e => (by decide : origin ≠ far) ((hm.zero origin far).mp e)
    · have t := hm.triangle origin east far
      have h : d east far = d origin east := by
        conv => lhs; rw [nf]
        rfl
      rw [h] at t
      exact t
  · rintro ⟨rfl, ha, hb, h⟩
    exact ⟨invariant_dist a b, metric_dist ha hb h, rfl, rfl⟩

/-- Even all axis symmetries and the same edge unit do not fix the diagonal. -/
theorem nonunique :
    ∃ d e : Reading, Invariant d ∧ Invariant e ∧ IsMetric d ∧ IsMetric e ∧
      d origin east = 1 ∧ e origin east = 1 ∧ d origin far ≠ e origin far := by
  exact ⟨dist 1 1, dist 1 2, invariant_dist 1 1, invariant_dist 1 2,
    metric_dist (by decide) (by decide) (by decide),
    metric_dist (by decide) (by decide) (by decide), rfl, rfl, by decide⟩

/-- Extra calibration: the path through the east vertex is geodesic. -/
theorem calibrate {d : Reading} {a : Nat} (hi : Invariant d) (hm : IsMetric d)
    (he : d origin east = a) (hp : d origin far = d origin east + d east far) :
    d = dist a (a + a) := by
  have nf := normal_form hi ((hm.zero origin origin).mpr rfl)
  have h : d east far = d origin east := by
    conv => lhs; rw [nf]
    rfl
  rw [h, he] at hp
  rw [he, hp] at nf
  exact nf

end SquareMetric
