import Color

/-! A fixed family of 16 triangular annuli.
The local probes are allowed to use any function of a single rim bit.
Reading one outer edge exactly implements such a query.
The decision task is to detect the parity sector, not the entire configuration. -/
namespace AnnulusCost
open Color Color.Annulus
abbrev Slot := Fin 4
abbrev World := Slot → Bool

def parity (w : World) := w 0 ^^ w 1 ^^ w 2 ^^ w 3
def flip (w : World) (i : Slot) : World := fun j => if i = j then !(w j) else w j
def at4 (a b c d : Bool) : World :=
  fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem slots (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

theorem unpack (w : World) : at4 (w 0) (w 1) (w 2) (w 3) = w := by
  funext i
  have h := slots i
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem flip_parity (w : World) (i : Slot) : parity (flip w i) = !(parity w) := by
  have h := slots i
  rcases h with rfl | rfl | rfl | rfl <;> simp [parity,flip]

def index (i j : Point) : Slot :=
  let t := if (col i + 1) % 4 = col j then i else j
  ⟨col t, Nat.mod_lt _ (by decide)⟩

def wire (i j : Point) (b : Bool) : Pair :=
  let rim := if col i = col j then z else if b then B else A
  plus rim (if outer i = outer j then z else C)

/-- Each edge is a field of one column bit or a constant. -/
def field (w : World) (i j : Point) := wire i j (w (index i j))

def circulation (w : World) : Pair :=
  plus (plus (plus (field w 0 1) (field w 1 2)) (field w 2 3)) (field w 3 0)

theorem outer_sum (w : World) : circulation w = if parity w then C else z := by
  have h : ∀ a b c d : Bool, circulation (at4 a b c d) =
      if parity (at4 a b c d) then C else z := by decide
  simpa only [unpack] using h (w 0) (w 1) (w 2) (w 3)

theorem rim_reads (i : Slot) :
    ∃ x y : Point, edge x y ∧ ∀ w, field w x y = (if w i then B else A) := by
  have h := slots i
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨0,1,by decide,fun _ => plus_z _⟩
  · exact ⟨1,2,by decide,fun _ => plus_z _⟩
  · exact ⟨2,3,by decide,fun _ => plus_z _⟩
  · exact ⟨3,0,by decide,fun _ => plus_z _⟩

def Balanced (w : World) : Prop :=
  (∀ i j, edge i j → field w i j = field w j i ∧ field w i j ≠ z) ∧
  (∀ i j k, edge i j → edge j k → edge k i →
    plus (plus (field w i j) (field w j k)) (field w k i) = z)

set_option maxHeartbeats 1400000 in
theorem all_balanced (w : World) : Balanced w := by
  have h : ∀ a b c d : Bool, Balanced (at4 a b c d) := by
    unfold Balanced
    decide
  simpa only [unpack] using h (w 0) (w 1) (w 2) (w 3)

/-- Transport from the outer root along three outer edges, followed by
one spoke for the inner vertices. -/
def potential (w : World) (i : Point) : Pair :=
  let p := field w 0 1
  let q := plus p (field w 1 2)
  let r := plus q (field w 2 3)
  let t := if col i = 0 then z else if col i = 1 then p else if col i = 2 then q else r
  if outer i then t else plus t C

theorem closed_solution (w : World) (hz : parity w = false) :
    Gradient edge (field w) (potential w) := by
  have h : ∀ a b c d : Bool, parity (at4 a b c d) = false →
      Gradient edge (field (at4 a b c d)) (potential (at4 a b c d)) := by
    unfold Gradient
    decide
  have hs := h (w 0) (w 1) (w 2) (w 3)
  rw [unpack] at hs
  exact hs hz

theorem integrates_iff (w : World) :
    (∃ f, Gradient edge (field w) f) ↔ parity w = false := by
  constructor
  · rintro ⟨f,hf⟩
    have s := one_step (d := field w) (by decide : edge 0 1)
    have t := Walk.step s (by decide : edge 1 2)
    have u := Walk.step t (by decide : edge 2 3)
    have loop : Walk edge (field w) 0 0 (circulation w) :=
      Walk.step u (by decide : edge 3 0)
    have hc := closed hf _ _ loop
    rw [outer_sum] at hc
    cases h : parity w
    · rfl
    · simp [h,C,z] at hc
  · exact fun hz => ⟨potential w, closed_solution w hz⟩


/-- In the local model a query may read any function of one column.
This includes every edge query by the definition of field. -/
inductive Tree where
  | leaf : Bool → Tree
  | ask : Slot → (Bool → Bool) → Tree → Tree → Tree

def depth : Tree → Nat
  | .leaf _ => 0
  | .ask _ _ l r => max (depth l) (depth r) + 1

def run (w : World) : Tree → Bool
  | .leaf b => b
  | .ask i f l r => if f (w i) then run w r else run w l

def trace (w : World) : Tree → List Slot
  | .leaf _ => []
  | .ask i f l r => i :: (if f (w i) then trace w r else trace w l)

theorem trace_bound (w : World) (T : Tree) : (trace w T).length ≤ depth T := by
  induction T with
  | leaf => simp [trace, depth]
  | ask i f l r hl hr =>
    rw [trace, List.length_cons, depth]
    split <;> omega

theorem unasked (w : World) (T : Tree) (i : Slot) (h : i ∉ trace w T) :
    run (flip w i) T = run w T := by
  induction T with
  | leaf => rfl
  | ask j f l r hl hr =>
    rw [trace, List.mem_cons] at h
    have ne : i ≠ j := fun e => h (Or.inl e)
    have rest := fun e => h (Or.inr e)
    have eq : flip w i j = w j := by simp [flip,ne]
    rw [run,run,eq]
    split <;> rename_i hf
    · rw [ite_eq_left hf] at rest
      exact hr rest
    · rw [ite_eq_right hf] at rest
      exact hl rest

def Solves (T : Tree) : Prop := ∀ w, run w T = parity w

/-- Even on a single branch of a correct tree, none of the four columns
can be skipped. The next local question may depend on all previous answers. -/
theorem every_column {T : Tree} (h : Solves T) (w : World) (i : Slot) :
    i ∈ trace w T := by
  apply Classical.byContradiction
  intro absent
  have eq := unasked w T i absent
  rw [h,h,flip_parity] at eq
  cases e : parity w <;> simp [e] at eq

theorem adaptive_lower {T : Tree} (h : Solves T) : 4 ≤ depth T := by
  let w : World := fun _ => false
  have hs : List.finRange 4 ⊆ trace w T := fun {i} _ => every_column h w i
  have hl := (List.nodup_finRange 4).length_le_of_subset hs
  rw [List.length_finRange] at hl
  exact Nat.le_trans hl (trace_bound w T)

def collect : List Slot → Bool → Tree
  | [], b => .leaf b
  | i :: is, b => .ask i id (collect is b) (collect is (!b))

def four : Tree := collect [0,1,2,3] false

theorem upper : Solves four ∧ depth four = 4 := by
  constructor
  · intro w
    have h : ∀ a b c d : Bool, run (at4 a b c d) four = parity (at4 a b c d) := by decide
    simpa only [unpack] using h (w 0) (w 1) (w 2) (w 3)
  · rfl

theorem local_exact (k : Nat) :
    (∃ T, Solves T ∧ depth T ≤ k) ↔ 4 ≤ k := by
  constructor
  · rintro ⟨T,h,b⟩
    exact Nat.le_trans (adaptive_lower h) b
  · intro b
    exact ⟨four,upper.1,by rw [upper.2]; exact b⟩

theorem global_exact (k : Nat) :
    Observes (fun u v => parity u ≠ parity v) k ↔ 1 ≤ k := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨i,_⟩ := hq (at4 false false false false) (at4 true false false false) (by decide)
    exact Nat.le_trans (Nat.succ_pos _) i.isLt
  · intro h
    exact ⟨fun _ => parity,fun _ _ e => ⟨⟨0,h⟩,e⟩⟩

end AnnulusCost

