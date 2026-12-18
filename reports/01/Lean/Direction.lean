import Observation
import Arithmetic
import SquareMetric
import Threshold

/-! Joint observations: each direction asks a yes/no question.
A peak counts full matches; no independence or probability law is required. -/
namespace Joint
variable {X : Type}

def score (qs : List (X → Bool)) (x y : X) : Nat :=
  qs.countP fun q => q x == q y

def Separates (qs : List (X → Bool)) : Prop :=
  ∀ x y, (∀ q ∈ qs, q x = q y) → x = y

theorem score_top (qs : List (X → Bool)) (x y : X) :
    score qs x y ≤ qs.length ∧
      (score qs x y = qs.length ↔ ∀ q ∈ qs, q x = q y) := by
  induction qs with
  | nil => simp [score]
  | cons q qs ih =>
    unfold score at *
    simp only [List.countP_cons, beq_iff_eq, List.length_cons, List.forall_mem_cons]
    by_cases he : q x = q y
    · simp [he, ih.2, ih.1]
    · have hl := ih.1
      simp [he]; omega

/-- Count only the part strictly above the penultimate score. -/
def peak (qs : List (X → Bool)) (xs : List X) (x : X) : Int :=
  Threshold.tail (xs.map fun y => (score qs x y : Int)) ((qs.length : Int) - 1)

theorem peak_count [DecidableEq X] (qs : List (X → Bool)) (h : Separates qs)
    (xs : List X) (x : X) : peak qs xs x = (xs.count x : Int) := by
  induction xs with
  | nil => simp [peak, Threshold.tail]
  | cons y ys ih =>
    unfold peak at *
    simp only [List.map_cons, Threshold.tail, ih, List.count_cons, beq_iff_eq]
    have e := score_top qs x y
    by_cases he : y = x
    · subst y
      have hs := (score_top qs x x).2.mpr (fun _ _ => rfl)
      simp [hs, Threshold.hinge, Int.max_def]; split <;> omega
    · have ne : score qs x y ≠ qs.length := fun t => he (h x y (e.2.mp t)).symm
      have hl := e.1
      have hp : (score qs x y : Int) - ((qs.length : Int) - 1) ≤ 0 := by omega
      simp [he, Threshold.hinge, Int.max_def, hp]

/-- All reference patterns and one threshold identify the joint data
    up to order exactly when the tests separate individual inputs. -/
theorem recovery_iff [DecidableEq X] (qs : List (X → Bool)) :
    (∀ xs ys : List X, (∀ x, peak qs xs x = peak qs ys x) → xs.Perm ys) ↔
    Separates qs := by
  constructor
  · intro hp u v e
    have h : ∀ x, score qs x u = score qs x v := by
      intro x
      clear hp
      induction qs with
      | nil => rfl
      | cons q qs ih =>
        have eq := e q (by simp)
        have tailEq := ih (fun t ht => e t (by simp [ht]))
        unfold score at *
        simp only [List.countP_cons, eq, tailEq]
    have p := hp [u] [v] (fun x => by simp [peak,h x])
    simpa using p
  · intro h xs ys e
    apply List.perm_iff_count.mpr
    intro x
    have he := e x
    rw [peak_count qs h,peak_count qs h] at he
    omega

/-- Equal marginal counts need not identify how columns are paired. -/
theorem margins_fail :
    let xs := [(false,false),(true,true)]
    let ys := [(false,true),(true,false)]
    xs.map Prod.fst = ys.map Prod.fst ∧ xs.map Prod.snd = (ys.map Prod.snd).reverse ∧
    xs.count (true,true) ≠ ys.count (true,true) := by decide

end Joint

namespace Directional
theorem axis_or_config (d : Nat) : 2*d = 2^d ↔ d = 1 ∨ d = 2 := by
  have h (k : Nat) : 2*(k+3) < 2^(k+3) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+3 = k+3+1 by omega, Nat.pow_succ]
      omega
  match d with
  | 0 | 1 | 2 => decide
  | k+3 =>
    have hh := h k
    omega

/-- Three allowed moves (1,0),(0,1),(-1,-1) reach every integer point. -/
theorem three_moves (x y : Int) :
    ∃ a b c : Nat, x = (a : Int) - c ∧ y = (b : Int) - c := by
  let c := (-x).toNat + (-y).toNat
  exact ⟨(x+c).toNat,(y+c).toNat,c,by unfold c; omega,by unfold c; omega⟩
end Directional

