import Std

/-! Nonnegative weighted binary cuts.  Sites carry no ambient geometry.
The list (a :: xs) names the terminals; repetition and order do not affect
the cost.  Multiplicity of a cut, in contrast, contributes additional ticks.
All calculations below are finite and use natural-number weights. -/
namespace Cuts
variable {X : Type}

abbrev System (X : Type) := List ((X → Bool) × Nat)

def step (q : X → Bool) (a b : X) : Nat := if q a = q b then 0 else 1

def active (q : X → Bool) (a : X) (xs : List X) : Bool :=
  xs.any fun x => q x != q a

def charge (q : X → Bool) (w : Nat) (a : X) (xs : List X) : Nat :=
  if active q a xs then w else 0

def cost : System X → X → List X → Nat
  | [], _, _ => 0
  | (q, w)::cs, a, xs => charge q w a xs + cost cs a xs

def dist (cs : System X) (a b : X) : Nat := cost cs a [b]

theorem charge_pair (q : X → Bool) (w : Nat) (a b : X) :
    charge q w a [b] = w * step q a b := by
  by_cases h : q a = q b
  · simp [charge, active, step, h]
  · simp [charge, active, step, h, Ne.symm h]

theorem dist_cons (q : X → Bool) (w : Nat) (cs : System X) (a b : X) :
    dist ((q,w)::cs) a b = w * step q a b + dist cs a b := by
  simp only [dist, cost, charge_pair]

theorem step_triangle (q : X → Bool) (a b c : X) :
    step q a c ≤ step q a b + step q b c := by
  simp only [step]
  split <;> split <;> split <;> grind

theorem dist_triangle (cs : System X) (a b c : X) :
    dist cs a c ≤ dist cs a b + dist cs b c := by
  induction cs with
  | nil => simp [dist, cost]
  | cons qw cs ih =>
    obtain ⟨q,w⟩ := qw
    have h := Nat.mul_le_mul_left w (step_triangle q a b c)
    rw [Nat.mul_add] at h
    simp only [dist_cons]
    omega

theorem dist_symm (cs : System X) (a b : X) : dist cs a b = dist cs b a := by
  induction cs with
  | nil => rfl
  | cons qw cs ih =>
    obtain ⟨q,w⟩ := qw
    simp only [dist_cons, ih, step, eq_comm]

theorem zero_iff (cs : System X) (a b : X) :
    dist cs a b = 0 ↔ ∀ q w, (q,w) ∈ cs → 0 < w → q a = q b := by
  induction cs with
  | nil => simp [dist, cost]
  | cons qw cs ih =>
    obtain ⟨q,w⟩ := qw
    rw [dist_cons, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨he,hr⟩ p v hv hp
      rcases List.mem_cons.mp hv with h | h
      · cases h
        by_cases hq : q a = q b
        · exact hq
        · simp [step, hq] at he
          omega
      · exact hr p v h hp
    · intro h
      refine ⟨?_, fun p v hv => h p v (List.mem_cons_of_mem _ hv)⟩
      by_cases hw : 0 < w
      · simp [step, h q w (by simp) hw]
      · simp [Nat.eq_zero_of_not_pos hw]

theorem triple (cs : System X) (a b c : X) :
    2 * cost cs a [b,c] = dist cs a b + dist cs b c + dist cs c a := by
  induction cs with
  | nil => rfl
  | cons qw cs ih =>
    obtain ⟨q,w⟩ := qw
    simp only [dist_cons, cost, charge, active, step, List.any_cons, List.any_nil]
    have splitBit (x : Bool) : x = true ∨ x = false := by cases x <;> simp
    rcases splitBit (q a) with ha|ha <;> rcases splitBit (q b) with hb|hb <;>
      rcases splitBit (q c) with hc|hc <;> simp [ha, hb, hc] <;> omega

/-- Route from x through xs and finally to b. -/
def path (d : X → X → Nat) (b : X) : X → List X → Nat
  | x, [] => d x b
  | x, y::ys => d x y + path d b y ys

theorem chord (q : X → Bool) (b x : X) (xs : List X) :
    step q x b ≤ path (step q) b x xs := by
  induction xs generalizing x with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    exact Nat.le_trans (step_triangle q x y b) (Nat.add_le_add_left (ih y) _)

theorem detour (q : X → Bool) (b x y : X) (xs : List X) (hy : y ∈ xs) :
    step q x y + step q y b ≤ path (step q) b x xs := by
  induction xs generalizing x with
  | nil => simp at hy
  | cons z zs ih =>
    rw [path]
    rcases List.mem_cons.mp hy with rfl | h
    · exact Nat.add_le_add_left (chord q b _ zs) _
    · have h1 := step_triangle q x z y
      have h2 := ih z h
      omega

theorem two_flips (q : X → Bool) (a : X) (xs : List X) (h : active q a xs) :
    2 ≤ path (step q) a a xs := by
  simp [active, List.any_eq_true] at h
  obtain ⟨y,hy,hne⟩ := h
  have hb := detour q a a y xs hy
  simpa [step, hne, Ne.symm hne] using hb

theorem no_flips (q : X → Bool) (a x : X) (xs : List X)
    (hx : q x = q a) (h : active q a xs = false) :
    path (step q) a x xs = 0 := by
  induction xs generalizing x with
  | nil => simp [path, step, hx]
  | cons y ys ih =>
    have hy : q y = q a := by
      by_cases he : q y = q a
      · exact he
      · simp [active, he] at h
    have hr : active q a ys = false := by simpa [active, hy] using h
    simp [path, step, hx, hy, ih y hy hr]

theorem path_cons (q : X → Bool) (w : Nat) (cs : System X) (a x : X) (xs : List X) :
    path (dist ((q,w)::cs)) a x xs =
      w * path (step q) a x xs + path (dist cs) a x xs := by
  induction xs generalizing x with
  | nil => simp only [path, dist_cons]
  | cons y ys ih =>
    simp only [path, dist_cons, ih, Nat.mul_add]
    omega

theorem path_empty (a x : X) (xs : List X) :
    path (dist []) a x xs = 0 := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simp only [path, ih]; rfl

theorem cycle_bound (cs : System X) (a : X) (xs : List X) :
    2 * cost cs a xs ≤ path (dist cs) a a xs := by
  induction cs with
  | nil => rw [path_empty]; exact Nat.le_refl _
  | cons qw cs ih =>
    obtain ⟨q,w⟩ := qw
    rw [cost, path_cons, Nat.mul_add]
    apply Nat.add_le_add _ ih
    by_cases h : active q a xs
    · rw [charge, ite_eq_left h, Nat.mul_comm 2 w]
      exact Nat.mul_le_mul_left _ (two_flips q a xs h)
    · simp [charge, h]

theorem cycle_exact (cs : System X) (a : X) (xs : List X) :
    2 * cost cs a xs = path (dist cs) a a xs ↔
    ∀ q w, (q,w) ∈ cs → 0 < w → active q a xs → path (step q) a a xs = 2 := by
  induction cs with
  | nil => simp [path_empty, cost]
  | cons qw cs ih =>
    obtain ⟨q,w⟩ := qw
    rw [cost, path_cons, Nat.mul_add]
    have h1 := cycle_bound cs a xs
    have h2 : 2 * charge q w a xs ≤ w * path (step q) a a xs := by
      by_cases h : active q a xs
      · rw [charge, ite_eq_left h, Nat.mul_comm 2 w]
        exact Nat.mul_le_mul_left _ (two_flips q a xs h)
      · simp [charge, h]
    constructor
    · intro he p v hv hp ht
      rcases List.mem_cons.mp hv with h | h
      · cases h
        have eq : 2 * charge q w a xs = w * path (step q) a a xs := by omega
        rw [charge, ite_eq_left ht, Nat.mul_comm 2 w] at eq
        exact Nat.eq_of_mul_eq_mul_left hp eq.symm
      · exact ih.mp (by omega) p v h hp ht
    · intro h
      have hr := ih.mpr (fun p v hv => h p v (List.mem_cons_of_mem _ hv))
      rw [hr]
      by_cases hw : 0 < w
      · cases ht : active q a xs with
        | true => rw [h q w (by simp) hw ht, charge, ite_eq_left ht, Nat.mul_comm 2 w]
        | false => simp [charge, ht, no_flips q a a xs rfl ht]
      · simp [charge, Nat.eq_zero_of_not_pos hw]

/-- Enlarging the list of terminals cannot lower active cut weight. -/
theorem cost_mono (cs : System X) (a : X) (xs ys : List X)
    (h : ∀ x, x ∈ xs → x ∈ ys) : cost cs a xs ≤ cost cs a ys := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons qw cs ih =>
    obtain ⟨q,w⟩ := qw
    rw [cost, cost]
    apply Nat.add_le_add _ ih
    by_cases ht : active q a xs
    · have hy : active q a ys := by
        simp [active, List.any_eq_true] at ht ⊢
        obtain ⟨x,hx,ne⟩ := ht
        exact ⟨x,h x hx,ne⟩
      simp [charge, ht, hy]
    · simp [charge, ht]

/-- Weight of cuts alternating along the cycle a-b-c-d-a. -/
def alternating : System X → X → X → X → X → Nat
  | [], _, _, _, _ => 0
  | (q,w)::cs, a,b,c,d =>
      (if q a = q c ∧ q b = q d ∧ q a ≠ q b then w else 0)
      + alternating cs a b c d

theorem quartet (cs : System X) (a b c d : X) :
    2 * (cost cs a [b,c,d] + alternating cs a b c d) =
      dist cs a b + dist cs b c + dist cs c d + dist cs d a := by
  induction cs with
  | nil => rfl
  | cons qw cs ih =>
    obtain ⟨q,w⟩ := qw
    simp only [dist_cons, cost, alternating, charge, active, step,
      List.any_cons, List.any_nil]
    have splitBit (x : Bool) : x = true ∨ x = false := by cases x <;> simp
    rcases splitBit (q a) with ha|ha <;> rcases splitBit (q b) with hb|hb <;>
      rcases splitBit (q c) with hc|hc <;> rcases splitBit (q d) with hd|hd <;>
        simp [ha, hb, hc, hd] <;> omega

/-- Four vertices in cyclic order, with distances of a 3 by 4 rectangle.
No plane or square roots are used in the finite model. -/
inductive Corner where
  | A | B | C | D
  deriving DecidableEq, Repr

open Corner

def table : Corner → Corner → Nat
  | A, B | B, A | C, D | D, C => 3
  | B, C | C, B | D, A | A, D => 4
  | A, C | C, A | B, D | D, B => 5
  | _, _ => 0

def one (v x : Corner) : Bool := decide (x = v)
def two (v w x : Corner) : Bool := one v x || one w x

/-- Seven bipartitions up to reversal. 0 ≤ t ≤ n will be the free parameter. -/
def rectangle (n t : Nat) : System Corner :=
  [(one A,t), (one B,t), (one C,t), (one D,t),
   (two A B,3*n-t), (two A D,2*n-t), (two A C,n-t)]

theorem rectangle_pairs (n t : Nat) (h : t ≤ n) (x y : Corner) :
    dist (rectangle n t) x y = table x y * n := by
  cases x <;> cases y <;>
    simp [dist, rectangle, table, cost, charge, active, one, two] <;> omega

theorem rectangle_total (n t : Nat) (h : t ≤ n) :
    cost (rectangle n t) A [B,C,D] = 6*n+t ∧
    alternating (rectangle n t) A B C D = n-t := by
  simp [rectangle, cost, alternating, charge, active, one, two]
  omega

/-- Even if all six distances are fixed to integer multiples of 3,4,5,
the price of the four sites can be any integer between 6n and 7n. -/
theorem attainable (n k : Nat) :
    (∃ cs : System Corner, (∀ x y, dist cs x y = table x y * n) ∧
                            cost cs A [B,C,D] = k) ↔
    6*n ≤ k ∧ k ≤ 7*n := by
  constructor
  · rintro ⟨cs, hp, hk⟩
    have hl := cost_mono cs A [B,C] [B,C,D] (by simp)
    have ht := triple cs A B C
    have hq := quartet cs A B C D
    simp only [hp,table,hk] at ht hq
    omega
  · rintro ⟨hl,hu⟩
    have h : k-6*n ≤ n := by omega
    refine ⟨rectangle n (k-6*n), rectangle_pairs _ _ h, ?_⟩
    rw [(rectangle_total _ _ h).1]
    omega

theorem equal_pairs_different_cost :
    let u := rectangle 1 1
    let v := rectangle 1 0
    (∀ x y, dist u x y = dist v x y) ∧
    (∀ x y z, cost u x [y,z] = cost v x [y,z]) ∧
    cost u A [B,C,D] = 7 ∧ cost v A [B,C,D] = 6 := by
  dsimp only
  refine ⟨?_,?_,by decide,by decide⟩
  · intro x y
    rw [rectangle_pairs 1 1 (by decide), rectangle_pairs 1 0 (by decide)]
  · intro x y z
    have h1 := triple (rectangle 1 1) x y z
    have h2 := triple (rectangle 1 0) x y z
    simp only [rectangle_pairs 1 1 (by decide), rectangle_pairs 1 0 (by decide)] at h1 h2
    omega

/-- An auxiliary site is specified by assigning it one bit per question.
It need not be represented by an existing site of X. -/
abbrev Probe (X : Type) := (X → Bool) → Bool

def arm : System X → Probe X → X → Nat
  | [], _, _ => 0
  | (q,w)::cs, o,x => (if q x = o q then 0 else w) + arm cs o x

def star (cs : System X) (o : Probe X) (a b c d : X) : Nat :=
  arm cs o a + arm cs o b + arm cs o c + arm cs o d

/-- For each question, satisfy the constraint on the first diagonal
if it has one. Otherwise satisfy the constraint on the second diagonal. -/
def junction (a b c : X) : Probe X :=
  fun q => if q a = q c then q a else q b

theorem tick_bounds (a b c d r : Bool) (w : Nat) :
    let paid := fun x y : Bool => if x = y then 0 else w
    let total := fun y => paid a y + paid b y + paid c y + paid d y
    let goal := paid a c + paid b d +
      2 * (if a = c ∧ b = d ∧ a ≠ b then w else 0)
    goal ≤ total r ∧ goal = total (if a = c then a else b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases r <;> simp <;> omega

/-- Exact optimum over all one-site extensions of the questions.
The minimum combined diagonal detour equals twice the alternating weight. -/
theorem best_probe (cs : System X) (o : Probe X) (a b c d : X) :
    let lower := dist cs a c + dist cs b d + 2 * alternating cs a b c d
    lower ≤ star cs o a b c d ∧ lower = star cs (junction a b c) a b c d := by
  induction cs with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons qw cs ih =>
    obtain ⟨q,w⟩ := qw
    have h := tick_bounds (q a) (q b) (q c) (q d) (o q) w
    have ht (x y : X) : w * step q x y = if q x = q y then 0 else w := by
      unfold step
      split <;> simp
    refine ⟨?_,?_⟩
    · have h1 := h.1
      have h2 := ih.1
      simp only [dist_cons, ht, alternating, star, arm] at h1 h2 ⊢
      omega
    · have h1 := h.2
      have h2 := ih.2
      simp only [dist_cons, ht, alternating, star, arm] at h1 h2 ⊢
      rw [Nat.mul_add]
      unfold junction at *
      have hadd {u v x y : Nat} (hu : u = v) (hx : x = y) : u + x = v + y := by rw [hu,hx]
      refine Eq.trans ?_ ((hadd h1 h2).trans ?_)
      · omega
      · ac_rfl

theorem arm_site (cs : System X) (x y : X) :
    arm cs (fun q => q y) x = dist cs x y := by
  induction cs with
  | nil => rfl
  | cons qw cs ih =>
    obtain ⟨q,w⟩ := qw
    simp only [arm, dist_cons, ih, step]
    split <;> simp

theorem crossing_slack (cs : System X) (a b c d o : X) :
    dist cs a c + dist cs b d + 2 * alternating cs a b c d ≤
      dist cs a o + dist cs b o + dist cs c o + dist cs d o := by
  have h := (best_probe cs (fun q => q o) a b c d).1
  simpa only [star,arm_site] using h

theorem crossing_exact (cs : System X) (a b c d o : X)
    (hac : dist cs a o + dist cs o c = dist cs a c)
    (hbd : dist cs b o + dist cs o d = dist cs b d) :
    2 * cost cs a [b,c,d] =
      dist cs a b + dist cs b c + dist cs c d + dist cs d a := by
  rw [dist_symm cs o c] at hac
  rw [dist_symm cs o d] at hbd
  have h := crossing_slack cs a b c d o
  have e := quartet cs a b c d
  omega

end Cuts
