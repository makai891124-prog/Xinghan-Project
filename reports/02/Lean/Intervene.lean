import Std

/-! A symbolic action is a permitted intervention followed by continuing
with the same apparatus. No assumption about the dimension of the state. -/
namespace Intervene
variable {X A Y : Type}

structure Lab (X A Y : Type) where
  act : A → X → X
  readout : X → Y

variable (m : Lab X A Y)

def run : List A → X → X
  | [],x => x
  | a::l,x => run l (m.act a x)

def Same (k : Nat) (x y : X) : Prop :=
  ∀ l : List A, l.length ≤ k → m.readout (run m l x) = m.readout (run m l y)

def Forever (x y : X) := ∀ l : List A, m.readout (run m l x) = m.readout (run m l y)

def Stable (R : X → X → Prop) : Prop :=
  ∀ x y, R x y → m.readout x = m.readout y ∧ ∀ a, R (m.act a x) (m.act a y)

theorem initial (x y : X) : Same m 0 x y ↔ m.readout x = m.readout y := by
  constructor
  · exact fun h => h [] (Nat.le_refl 0)
  · intro h l le
    have e : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst l
    exact h

theorem refine_once (k : Nat) (x y : X) : Same m (k+1) x y ↔
    m.readout x = m.readout y ∧ ∀ a, Same m k (m.act a x) (m.act a y) := by
  constructor
  · intro h
    exact ⟨h [] (Nat.zero_le _),fun a l le => h (a::l) (Nat.succ_le_succ le)⟩
  · rintro ⟨h,f⟩ (_|⟨a,l⟩) le
    · exact h
    · exact f a l (Nat.le_of_succ_le_succ le)

theorem congruent : Stable m (Forever m) :=
  fun _ _ h => ⟨h [],fun a l => h (a::l)⟩

theorem largest {R : X → X → Prop} (s : Stable m R) (x y : X) (h : R x y) :
    Forever m x y := by
  intro l
  induction l generalizing x y with
  | nil => exact (s x y h).1
  | cons a l ih => exact ih _ _ ((s x y h).2 a)

theorem stop (k : Nat) (h : ∀ x y, Same m k x y → Same m (k+1) x y) (x y : X) :
    Same m k x y ↔ Forever m x y := by
  have s : Stable m (Same m k) := fun u v f => (refine_once _ _ _ _).mp (h u v f)
  exact ⟨largest m s x y, fun f l _ => f l⟩

/-- true advances the counter toward zero; false holds it. -/
def timer : Lab Nat Bool Bool := ⟨fun a x => if a then x-1 else x,fun x => x == 0⟩

theorem elapsed (l : List Bool) (x : Nat) : run timer l x = x - l.count true := by
  induction l generalizing x with
  | nil => simp [run]
  | cons a l ih =>
    rw [run,ih]
    cases a <;> simp [timer] <;> omega

/-- For all depths, two states agree until an intervention of that depth. -/
theorem exact_delay (n k : Nat) : Same timer k n (n+1) ↔ k < n := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro le
    have e := h (List.replicate n true) (by simpa using le)
    rw [elapsed,elapsed] at e
    simp [timer] at e
  · intro lt l le
    have c : l.count true ≤ l.length := List.count_le_length
    rw [elapsed,elapsed]
    apply Bool.eq_iff_iff.mpr
    simp only [timer,beq_iff_eq]
    have a : n - l.count true ≠ 0 := by omega
    have b : n+1 - l.count true ≠ 0 := by omega
    simp [a,b]

end Intervene


