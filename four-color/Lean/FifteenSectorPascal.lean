import FifteenPhase

/-!
逐个分量交换，直接算公分子中指定次数的系数。只用二元帕斯卡递推，零次分量、重复步长和空表均允许。
-/
namespace Xinghan.Marked.Sector

/-- Coefficient of t^j in (1+t)^a, over the binary field. -/
def pascal : Nat → Nat → Bool
  | _,0 => true
  | 0,_+1 => false
  | a+1,j+1 => pascal a (j+1) ^^ pascal a j

/-- Sum over all independent component exchanges at a fixed exponent.
    Common denominator powers have been added to a before calling. -/
def orbit : List Nat → Nat → Nat → Bool
  | [],a,j => pascal a j
  | d::ds,a,j => orbit ds a j ^^ orbit ds (a+d) j

def need : List Nat → Bool
  | [] => true
  | d::ds => decide (d%2=1) && need ds

theorem interchange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem step (ds : List Nat) (a j : Nat) :
    orbit ds (a+1) (j+1) = (orbit ds a (j+1) ^^ orbit ds a j) := by
  induction ds generalizing a with
  | nil => rfl
  | cons d ds ih =>
    rw [orbit,ih,show a+1+d=a+d+1 by omega,ih,interchange,orbit,orbit]

theorem at_zero (ds : List Nat) (a : Nat) :
    orbit ds a 0 = decide (ds=[]) := by
  induction ds generalizing a with
  | nil => simp [orbit,pascal]
  | cons d ds ih => simp [orbit,ih]

theorem difference (ds : List Nat) (a j d : Nat) :
    orbit ((d+1)::ds) a (j+1) =
      (orbit (d::ds) a (j+1) ^^ orbit ds (a+d) j) := by
  rw [orbit,← Nat.add_assoc,step,orbit]
  cases orbit ds a (j+1) <;> cases orbit ds (a+d) (j+1) <;>
    cases orbit ds (a+d) j <;> rfl

theorem even_zero (ds : List Nat) (a j : Nat) :
    orbit (0::ds) a j = false := by simp [orbit]


theorem lower (ds : List Nat) (a j : Nat) (h : j<ds.length) :
    orbit ds a j = false := by
  induction ds generalizing j a with
  | nil => simp at h
  | cons d ds ih =>
    cases j with
    | zero => simp [at_zero]
    | succ j =>
      have e : j<ds.length := by simp at h;exact h
      clear h
      induction d with
      | zero => exact even_zero _ _ _
      | succ d t => simp [difference,t,ih _ _ e]

theorem parity_step (d : Nat) (p : Bool) :
    (decide ((d+1)%2=1) && p) = ((decide (d%2=1) && p) ^^ p) := by
  have h : (d+1)%2=1 ↔ ¬(d%2=1) := by omega
  simp only [h,decide_not]
  cases decide (d%2=1) <;> cases p <;> rfl

theorem first (ds : List Nat) (a : Nat) :
    orbit ds a ds.length = need ds := by
  induction ds generalizing a with
  | nil => simp [orbit,need,pascal]
  | cons d ds ih =>
    simp only [List.length_cons]
    induction d with
    | zero => rw [even_zero];rfl
    | succ d t => rw [difference,t,ih,need,need,parity_step]

theorem all_odd (ds : List Nat) : need ds=true ↔ ∀ d ∈ ds, d%2=1 := by
  induction ds <;> simp_all [need]

theorem first_iff (ds : List Nat) (a j : Nat) (h : j≤ds.length) :
    orbit ds a j=true ↔ j=ds.length ∧ ∀ d ∈ ds, d%2=1 := by
  rcases Nat.eq_or_lt_of_le h with rfl|r
  · simp only [first,all_odd,true_and]
  simp only [lower ds a j r,Nat.ne_of_lt r,false_and,Bool.false_eq_true]

end Xinghan.Marked.Sector
