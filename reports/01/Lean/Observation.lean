import Std

/-! Observations are functions. No order, lengths or linear structure on their
sources are assumed. Choice is used only to extend functions off an image. -/
namespace Observation
variable {X Y Z U V I : Type}

def Stable (q : X → Y) (f : X → Z) : Prop :=
  ∀ x y, q x = q y → f x = f y

/-- When the codomain has a default value, descend exactly the stable questions. -/
theorem descends [Inhabited Z] (q : X → Y) (f : X → Z) :
    (∃ g : Y → Z, ∀ x, g (q x) = f x) ↔ Stable q f := by
  classical
  constructor
  · rintro ⟨g,h⟩ x y e
    rw [← h x, ← h y, e]
  · intro h
    refine ⟨fun y => if e : ∃ x, q x = y then f (Classical.choose e) else default, ?_⟩
    intro x
    have hx : ∃ u, q u = q x := ⟨x,rfl⟩
    simp only [dite_eq_left hx]
    exact h _ _ (Classical.choose_spec hx)

/-- Finer observations continue to answer all old stable questions. -/
theorem refine_reading {q : X → Y} {f : X → Z} (h : Stable q f) (r : X → V) :
    Stable (fun x => (q x, r x)) f :=
  fun x y e => h x y (congrArg Prod.fst e)

/-- A new column loses no old information. Does it separate any new pair? -/
theorem redundant (q : X → Y) (r : X → Z) :
    (∀ x y, (q x, r x) = (q y, r y) ↔ q x = q y) ↔ Stable q r := by
  constructor
  · intro h x y e
    exact congrArg Prod.snd ((h x y).mpr e)
  · intro h x y
    exact ⟨fun e => congrArg Prod.fst e, fun e => Prod.ext e (h x y e)⟩

/-- Each position reads its named source. Two positions may reuse one source. -/
def read (r : I → U) (a : U → Bool) : I → Bool := fun i => a (r i)
def Possible (r : I → U) (w : I → Bool) : Prop := ∃ a, read r a = w

theorem possible_iff (r : I → U) (w : I → Bool) :
    Possible r w ↔ Stable r w := by
  rw [← descends]
  exact ⟨fun ⟨a,h⟩ => ⟨a,fun i => congrFun h i⟩,
         fun ⟨a,h⟩ => ⟨a,funext h⟩⟩

/-- With all binary assignments available the forced equalities recover reuse. -/
theorem recover (r : I → U) (i j : I) :
    (∀ w, Possible r w → w i = w j) ↔ r i = r j := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction; intro ne
    let a : U → Bool := fun u => decide (r i = u)
    have he := h (read r a) ⟨a,rfl⟩
    simp [read, a, ne] at he
  · intro e w hw
    exact (possible_iff r w).mp hw i j e

/-- More realizable traces are exactly fewer forced identifications. -/
theorem trace_inclusion (r : I → U) (s : I → V) :
    (∀ w, Possible r w → Possible s w) ↔
    (∀ i j, s i = s j → r i = r j) := by
  constructor
  · intro h i j e
    exact (recover r i j).mp (fun w hw => (recover s i j).mpr e w (h w hw))
  · intro h w hw
    exact (possible_iff s w).mpr (fun i j e => (possible_iff r w).mp hw i j (h i j e))

theorem independent_iff (r : I → U) :
    (∀ w, Possible r w) ↔ Function.Injective r := by
  constructor
  · intro h i j e
    exact (recover (fun x : I => x) i j).mp
      (fun w _ => (possible_iff r w).mp (h w) i j e)
  · intro h w
    exact (possible_iff r w).mpr (fun _ _ e => congrArg w (h e))

theorem faithful_iff (r : I → U) :
    Function.Injective (read r) ↔ Function.Surjective r := by
  classical
  constructor
  · intro hi u
    apply Classical.byContradiction; intro hn
    have he : read r (fun v => decide (v = u)) = read r (fun _ => false) := by
      funext i
      have h : r i ≠ u := fun e => hn ⟨i,e⟩
      simp [read, h]
    have hc := congrFun (hi he) u
    simp at hc
  · intro hs a b he
    funext u
    obtain ⟨i,rfl⟩ := hs u
    exact congrFun he i

/-- The traces seen in an experiment are sufficient precisely if every
    pair of different sources used here has been separated in some trial. -/
theorem trials_iff (r : I → U) (trial : (U → Bool) → Prop) :
    (∀ i j, (∀ a, trial a → read r a i = read r a j) ↔ r i = r j) ↔
    (∀ i j, r i ≠ r j → ∃ a, trial a ∧ read r a i ≠ read r a j) := by
  classical
  constructor
  · intro h i j ne
    apply Classical.byContradiction; intro bad
    apply ne
    apply (h i j).mp
    intro a ha
    apply Classical.byContradiction; intro neq
    exact bad ⟨a,ha,neq⟩
  · intro h i j
    constructor
    · intro e
      apply Classical.byContradiction; intro ne
      obtain ⟨a,ha,neq⟩ := h i j ne
      exact neq (e a ha)
    · intro e a _
      exact congrArg a e


/-- One operation can be performed on observed data without a choice of
representatives exactly when the observational equivalence is a congruence.
For readings never attained the induced operator need not be unique. -/
theorem binary_descends [Inhabited Y] (q : X → Y) (op : X → X → X) :
    (∃ b : Y → Y → Y, ∀ x y, b (q x) (q y) = q (op x y)) ↔
    (∀ x x' y y', q x = q x' → q y = q y' → q (op x y) = q (op x' y')) := by
  constructor
  · rintro ⟨b,h⟩ x x' y y' e₁ e₂
    rw [← h x y, ← h x' y', e₁, e₂]
  · intro h
    let readPair : X × X → Y × Y := fun p => (q p.1, q p.2)
    let after : X × X → Y := fun p => q (op p.1 p.2)
    have hs : Stable readPair after :=
      fun u v e => h u.1 v.1 u.2 v.2 (congrArg Prod.fst e) (congrArg Prod.snd e)
    obtain ⟨g,hg⟩ := (descends readPair after).mpr hs
    exact ⟨fun u v => g (u,v), fun x y => hg (x,y)⟩

end Observation
