import Std

/-!
Finite query model, conditional on a readout table. No quantum mechanics is
postulated by Lean. A turn means a controlled full winding of identical
nontrivial charges with a calibrated coherent reference, followed by an ideal
binary interference readout. Fusions here reveal only the common fusion rule,
not amplitudes, topological spins, channel histories, or preparation costs.
-/
namespace Braid

inductive Label where
  | first | second | third
  deriving DecidableEq, Repr

inductive World where
  | toric
  | doubleSemion (boson : Label)
  deriving DecidableEq, Repr

def nextLabel : Label → Label
  | .first => .second
  | .second => .third
  | .third => .first

/-- An exponent k means topological spin i^k. For toric, the third label is chosen
as the fermion. Interchanging the semion and anti-semion in the other
model does not affect any answer: their exponents are both odd. -/
def quarter : World → Label → Nat
  | .toric, x => if x = .third then 2 else 0
  | .doubleSemion b, x =>
      if x = b then 0 else if x = nextLabel b then 1 else 3

/-- For two identical order-two charges, a full winding gives i^(-2k).
True codes the negative sign, false the positive sign. -/
def turn (w : World) (x : Label) : Bool := quarter w x % 2 == 1

theorem toric_turn (x : Label) : turn .toric x = false := by
  cases x <;> decide

theorem semion_turn (b x : Label) : turn (.doubleSemion b) x = decide (x ≠ b) := by
  cases b <;> cases x <;> decide

/-- Two bits for the common fusion labels, with (false,false) the vacuum. -/
abbrev Charge := Bool × Bool

def fuse (u v : Charge) : Charge := (u.1 ^^ v.1, u.2 ^^ v.2)

inductive Plan where
  | report (doubleSemion : Bool)
  | fusion (u v z : Charge) (yes no : Plan)
  | winding (x : Label) (negative positive : Plan)

/-- Count only the controlled full-winding probes actually executed.
Free fusion-table questions and arbitrary adaptive branches are allowed. -/
def spent : Plan → World → Nat
  | .report _, _ => 0
  | .fusion u v z y n, w => if fuse u v = z then spent y w else spent n w
  | .winding x y n, w => (if turn w x then spent y w else spent n w) + 1

def run : Plan → World → Bool
  | .report r, _ => r
  | .fusion u v z y n, w => if fuse u v = z then run y w else run n w
  | .winding x y n, w => if turn w x then run y w else run n w

def target : World → Bool
  | .toric => false
  | .doubleSemion _ => true

def Solves (D : World → Prop) (p : Plan) : Prop :=
  ∀ w, D w → run p w = target w

def Exact (D : World → Prop) (k : Nat) : Prop :=
  (∃ p, Solves D p ∧ ∀ w, D w → spent p w ≤ k) ∧
  (∀ p, Solves D p → ∃ w, D w ∧ k ≤ spent p w)

theorem free_constant (p : Plan) (w v : World) (h : spent p w = 0) :
    run p w = run p v := by
  induction p with
  | report => rfl
  | fusion u v z y n hy hn =>
      by_cases e : fuse u v = z
      · simp only [spent, run, ite_eq_left e] at h ⊢
        exact hy h
      · simp only [spent, run, ite_eq_right e] at h ⊢
        exact hn h
  | winding =>
      simp only [spent] at h
      omega

theorem one_collision (p : Plan) (h : spent p .toric ≤ 1) :
    ∃ b, run p .toric = run p (.doubleSemion b) := by
  induction p with
  | report => exact ⟨.first, rfl⟩
  | fusion u v z y n hy hn =>
      simp only [spent] at h
      by_cases e : fuse u v = z
      · simp only [run, ite_eq_left e] at h ⊢
        exact hy h
      · simp only [run, ite_eq_right e] at h ⊢
        exact hn h
  | winding x y n _ _ =>
      refine ⟨x, ?_⟩
      simp [spent, toric_turn] at h
      simpa [run, toric_turn, semion_turn] using
        free_constant n .toric (.doubleSemion x) (by omega)

/-- A label is given whose charge would be semionic in the second phase. -/
def Marked (m : Label) : World → Prop
  | .toric => True
  | .doubleSemion b => m ≠ b

def single (m : Label) : Plan := .winding m (.report true) (.report false)
def pair (x y : Label) : Plan := .winding x (.report true) (single y)

theorem marked_exact (m : Label) : Exact (Marked m) 1 := by
  constructor
  · refine ⟨single m, ?_, by intro w _; simp [single, spent]⟩
    intro w hw
    cases w with
    | toric => simp [single, run, target, toric_turn]
    | doubleSemion b =>
      change m ≠ b at hw
      simp [single, run, target, semion_turn, hw]
  · intro p hp
    refine ⟨.toric, trivial, ?_⟩
    by_cases h : spent p .toric = 0
    · have hm : m ≠ nextLabel m := by cases m <;> decide
      have e := free_constant p .toric (.doubleSemion (nextLabel m)) h
      rw [hp .toric trivial, hp (.doubleSemion (nextLabel m)) hm] at e
      cases e
    · omega

theorem distinct_pair (x y : Label) (hxy : x ≠ y) :
    Solves (fun _ => True) (pair x y) := by
  intro w _
  cases w with
  | toric => simp [pair, single, run, target, toric_turn]
  | doubleSemion b =>
      by_cases hx : x = b
      · subst b
        simp [pair, single, run, target, semion_turn, Ne.symm hxy]
      · simp [pair, single, run, target, semion_turn, hx]

theorem unmarked_exact : Exact (fun _ => True) 2 := by
  constructor
  · refine ⟨pair .first .second, distinct_pair .first .second (by decide), ?_⟩
    intro w _
    simp [pair, single, spent]
    split <;> decide
  · intro p hp
    refine ⟨.toric, trivial, ?_⟩
    by_cases h : spent p .toric ≤ 1
    · obtain ⟨b,he⟩ := one_collision p h
      rw [hp .toric trivial, hp (.doubleSemion b) trivial] at he
      cases he
    · omega

end Braid
