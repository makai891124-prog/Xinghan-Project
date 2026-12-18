import Std

/-!
Conflict means "must be told apart", not physical identity.
Coordinates are simultaneous binary answers. No restrictions on the admissible
questions or on the placement of the wires are imposed here.
-/ 
namespace Color
variable {V : Type}

/-- Each conflict must be separated in at least one coordinate. -/
def Observes (E : V → V → Prop) (k : Nat) : Prop :=
  ∃ q : Fin k → V → Bool, ∀ x y, E x y → ∃ i, q i x ≠ q i y

def Colorable (E : V → V → Prop) (m : Nat) : Prop :=
  ∃ c : V → Fin m, ∀ x y, E x y → c x ≠ c y

def pack {k : Nat} (f : Fin k → Bool) : BitVec k :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem read_pack {k : Nat} (f : Fin k → Bool) (i : Fin k) :
    (pack f).getLsbD i.val = f i := by
  unfold pack
  rw [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn]
  simp [i.isLt]

/-- The equality holds for k=0 as well, and for arbitrary vertex types. -/
theorem binary_iff (E : V → V → Prop) (k : Nat) :
    Observes E k ↔ Colorable E (2^k) := by
  constructor
  · rintro ⟨q,h⟩
    refine ⟨fun x => (pack fun i => q i x).toFin, ?_⟩
    intro x y hxy eq
    obtain ⟨i,hi⟩ := h x y hxy
    have hb := congrArg (fun v : BitVec k => v.getLsbD i.val) (BitVec.eq_of_toFin_eq eq)
    apply hi
    simpa only [read_pack] using hb
  · rintro ⟨c,h⟩
    refine ⟨fun i x => (BitVec.ofFin (c x)).getLsbD i.val, ?_⟩
    intro x y hxy
    apply Classical.byContradiction
    intro failed
    apply h x y hxy
    have he : BitVec.ofFin (c x) = BitVec.ofFin (c y) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      exact Classical.byContradiction (fun ne => failed ⟨⟨i,hi⟩,ne⟩)
    exact congrArg BitVec.toFin he

/-- The characterization by the chromatic number, assuming it is known. -/
theorem optimal_threshold (E : V → V → Prop) (m : Nat) (enough : Colorable E m)
    (least : ∀ n, Colorable E n → m ≤ n) (k : Nat) :
    Observes E k ↔ m ≤ 2^k := by
  rw [binary_iff]
  constructor
  · exact least _
  · intro h
    obtain ⟨c,hc⟩ := enough
    exact ⟨fun x => Fin.castLE h (c x),
      fun x y hxy eq => hc x y hxy (Fin.ext (congrArg (@Fin.val (2^k)) eq))⟩

def complete (n : Nat) (x y : Fin n) : Prop := x ≠ y

theorem clique_palette (n m : Nat) : Colorable (complete n) m ↔ n ≤ m := by
  constructor
  · rintro ⟨c,hc⟩
    have nd : ((List.finRange n).map c).Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact List.Pairwise.imp (fun {x y} h => hc x y h) (List.nodup_finRange n)
    have le := nd.length_le_of_subset (l₂ := List.finRange m)
      (fun {a} _ => List.mem_finRange a)
    simpa using le
  · intro h
    exact ⟨Fin.castLE h,fun _ _ hxy e => hxy (Fin.ext (congrArg (@Fin.val m) e))⟩

theorem clique_binary (n k : Nat) : Observes (complete n) k ↔ n ≤ 2^k := by
  rw [binary_iff,clique_palette]

theorem k4_exact (k : Nat) : Observes (complete 4) k ↔ 2 ≤ k := by
  rw [clique_binary]
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro hlt
    have : 2^k < 2^2 := Nat.pow_lt_pow_right (by decide) hlt
    omega
  · intro h
    exact Nat.pow_le_pow_right (by decide : 0 < 2) h

/-- The four symbols are the elements of the additive group F₂². -/
abbrev Pair := Bool × Bool
def z : Pair := (false,false)
def plus (a b : Pair) : Pair := (a.1 ^^ b.1, a.2 ^^ b.2)

theorem plus_z (a : Pair) : plus a z = a := by simp [plus,z]
theorem z_plus (a : Pair) : plus z a = a := by simp [plus,z]
theorem plus_self (a : Pair) : plus a a = z := by simp [plus,z]
theorem comm (a b : Pair) : plus a b = plus b a := by simp [plus,Bool.xor_comm]
theorem assoc (a b c : Pair) : plus (plus a b) c = plus a (plus b c) := by
  simp [plus]
theorem cancel (a b : Pair) : plus a (plus a b) = b := by
  rw [← assoc,plus_self,z_plus]
theorem plus_zero_iff (a b : Pair) : plus a b = z ↔ a = b := by
  constructor
  · intro h
    rw [← plus_z a, ← h, cancel]
  · rintro rfl
    exact plus_self _
theorem telescope (a b c : Pair) : plus (plus a b) (plus b c) = plus a c := by
  rw [assoc,cancel]

def Proper (E : V → V → Prop) (c : V → Pair) : Prop :=
  ∀ x y, E x y → c x ≠ c y

def Nonzero (E : V → V → Prop) (d : V → V → Pair) : Prop :=
  ∀ x y, E x y → d x y ≠ z

def Gradient (E : V → V → Prop) (d : V → V → Pair) (c : V → Pair) : Prop :=
  ∀ x y, E x y → d x y = plus (c x) (c y)

theorem two_coordinates (E : V → V → Prop) :
    Observes E 2 ↔ ∃ c, Proper E c := by
  constructor
  · rintro ⟨q,h⟩
    refine ⟨fun x => (q 0 x, q 1 x), ?_⟩
    intro x y hxy e
    obtain ⟨i,hi⟩ := h x y hxy
    have hcase : i = 0 ∨ i = 1 := by omega
    rcases hcase with h0 | h1
    · subst i
      exact hi (congrArg Prod.fst e)
    · subst i
      exact hi (congrArg Prod.snd e)
  · rintro ⟨c,h⟩
    refine ⟨fun i x => if i.val = 0 then (c x).1 else (c x).2, ?_⟩
    intro x y hxy
    by_cases hfst : (c x).1 = (c y).1
    · exact ⟨1,fun eq => h x y hxy (Prod.ext hfst eq)⟩
    · exact ⟨0,hfst⟩

theorem proper_iff_nonzero {E : V → V → Prop} {d : V → V → Pair} {c : V → Pair}
    (h : Gradient E d c) : Proper E c ↔ Nonzero E d := by
  constructor
  · intro hp x y exy
    rw [h x y exy]
    exact fun e => hp x y exy ((plus_zero_iff _ _).mp e)
  · intro hn x y exy e
    apply hn x y exy
    rw [h x y exy,e,plus_self]

/-- A walk is indexed by its endpoints and the sum of its labels. -/
inductive Walk (E : V → V → Prop) (d : V → V → Pair) : V → V → Pair → Prop where
  | nil (x : V) : Walk E d x x z
  | step {x y w : V} {a : Pair} : Walk E d x y a → E y w → Walk E d x w (plus a (d y w))

def Flat (E : V → V → Prop) (d : V → V → Pair) : Prop :=
  ∀ x a, Walk E d x x a → a = z

variable {E : V → V → Prop} {d : V → V → Pair} {x y w : V} {a b : Pair}

theorem one_step (e : E x y) : Walk E d x y (d x y) := by
  simpa only [z_plus] using Walk.step (d := d) (Walk.nil x) e

theorem join (h₁ : Walk E d x y a) (h₂ : Walk E d y w b) :
    Walk E d x w (plus a b) := by
  induction h₂ with
  | nil => rw [plus_z]; exact h₁
  | step _ e ih => rw [← assoc]; exact Walk.step ih e

theorem backward (sym : ∀ u v, E u v → E v u)
    (und : ∀ u v, E u v → d u v = d v u)
    (h : Walk E d x y a) : Walk E d y x a := by
  induction h with
  | nil => exact Walk.nil _
  | @step j k s _ e ih =>
    rw [comm,und j k e]
    exact join (one_step (sym j k e)) ih

theorem endpoints {c : V → Pair} (hg : Gradient E d c) (h : Walk E d x y a) :
    a = plus (c x) (c y) := by
  induction h with
  | nil => rw [plus_self]
  | @step j k s _ e ih => rw [ih,hg j k e,telescope]

theorem closed {c : V → Pair} (hg : Gradient E d c) : Flat E d := by
  intro u s h
  rw [endpoints hg h,plus_self]

/-- A symmetric edge labeling on a rooted connected graph integrates to a vertex
coloring exactly when every closed walk has zero sum. -/
theorem integrate (r : V) (sym : ∀ u v, E u v → E v u)
    (und : ∀ u v, E u v → d u v = d v u)
    (reach : ∀ u, ∃ s, Walk E d r u s) :
    (∃ c, Gradient E d c) ↔ Flat E d := by
  constructor
  · rintro ⟨c,hc⟩
    exact closed hc
  · intro hf
    let c : V → Pair := fun u => Classical.choose (reach u)
    have hc (u : V) : Walk E d r u (c u) := Classical.choose_spec (reach u)
    refine ⟨c,?_⟩
    intro u v e
    have loop := join (Walk.step (hc u) e) (backward sym und (hc v))
    have he := (plus_zero_iff _ _).mp (hf r _ loop)
    rw [← he,cancel]

/-- Solutions differ only by a constant translation on this component. -/
theorem uniqueness (r : V) (reach : ∀ u, ∃ s, Walk E d r u s)
    {c b : V → Pair} (hc : Gradient E d c) (hb : Gradient E d b) :
    ∀ u, b u = plus (plus (b r) (c r)) (c u) := by
  intro u
  obtain ⟨s,hs⟩ := reach u
  rw [assoc,← endpoints hc hs,endpoints hb hs,cancel]

/-- A global certificate: nonzero edge differences and vanishing circulation. -/
theorem two_iff_flat (r : V) (sym : ∀ u v, E u v → E v u)
    (reach : ∀ D : V → V → Pair, ∀ u, ∃ s, Walk E D r u s) :
    Observes E 2 ↔ ∃ D : V → V → Pair, Nonzero E D ∧
        (∀ u v, E u v → D u v = D v u) ∧ Flat E D := by
  rw [two_coordinates]
  constructor
  · rintro ⟨c,hc⟩
    let D := fun u v => plus (c u) (c v)
    have hg : Gradient E D c := fun _ _ _ => rfl
    exact ⟨D,(proper_iff_nonzero hg).mp hc,fun _ _ _ => comm _ _,closed hg⟩
  · rintro ⟨D,hn,hu,hf⟩
    obtain ⟨c,hc⟩ := (integrate r sym hu (reach D)).mpr hf
    exact ⟨c,(proper_iff_nonzero hc).mpr hn⟩


/-- A bit is label-free up to reversing 0 and 1 if the partition into
same-answer classes is invariant under every relabeling. -/
def LabelFree (q : Pair → Bool) : Prop :=
  ∀ p : Pair → Pair, Function.Injective p →
    ∀ x y, q (p x) = q (p y) ↔ q x = q y

def swap (x : Pair) := (x.2,x.1)
def shear (x : Pair) := (x.1,x.1 ^^ x.2)

theorem shear_twice (x : Pair) : shear (shear x) = x := by simp [shear]

/-- Four labels allow an encoding by two bits but privilege no individual
binary partition, even when an overall bit reversal is ignored. -/
theorem no_canonical_bit (q : Pair → Bool) (h : LabelFree q) :
    ∀ x, q x = q z := by
  let a : Pair := (true,false)
  let b : Pair := (false,true)
  let c : Pair := (true,true)
  have hs : Function.Injective swap := fun _ _ e =>
    Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have ht : Function.Injective shear := by
    intro x y e
    rw [← shear_twice x, ← shear_twice y, e]
  have hu : Function.Injective (plus a) := by
    intro x y e
    rw [← cancel a x, ← cancel a y,e]
  have ha : q z = q a := by
    apply Classical.byContradiction
    intro ne
    have nb : q z ≠ q b := fun e => ne ((h swap hs z a).mp e)
    have hab : q a = q b := by
      cases e₁ : q z <;> cases e₂ : q a <;> cases e₃ : q b <;> simp_all
    have hzc : q z = q c := (h (plus a) hu a b).mpr hab
    exact ne ((h shear ht z a).mp hzc)
  have hb : q z = q b := (h swap hs z a).mpr ha
  have hc : q z = q c := (h shear ht z a).mpr ha
  rintro ⟨x,y⟩
  cases x <;> cases y
  · rfl
  · exact hb.symm
  · exact ha.symm
  · exact hc.symm

namespace Annulus
/-- Vertices 0..3 are the outer rim, 4..7 the inner rim, in cyclic order. -/
abbrev Point := Fin 8
def A : Pair := (true,false)
def B : Pair := (false,true)
def C : Pair := (true,true)

def col (i : Point) := i.val % 4
def outer (i : Point) : Bool := decide (i.val < 4)

/-- Rim moves, inward spokes, and a diagonal in each of the four cells. -/
def forward (i j : Point) : Bool :=
  ((col i + 1) % 4 == col j && (outer i || !outer j)) ||
  (col i == col j && outer i && !outer j)
def edge (i j : Point) : Prop := (forward i j || forward j i) = true

def label (i j : Point) : Pair :=
  let rim := if col i = col j then z
             else if (col i = 1 ∧ col j = 2) ∨ (col i = 2 ∧ col j = 1) then B
             else A
  plus rim (if outer i = outer j then z else C)

instance edge_dec (i j : Point) : Decidable (edge i j) := by unfold edge; infer_instance

theorem local_checks :
    (∀ i j, edge i j → edge j i ∧ label i j = label j i ∧ label i j ≠ z) ∧
    (∀ i j k, edge i j → edge j k → edge k i →
       plus (plus (label i j) (label j k)) (label k i) = z) := by
  decide

theorem outside : Walk edge label 0 0 C := by
  have s := one_step (d := label) (by decide : edge 0 1)
  have t := Walk.step s (by decide : edge 1 2)
  have u := Walk.step t (by decide : edge 2 3)
  exact Walk.step u (by decide : edge 3 0)

theorem obstruction : ¬Flat edge label ∧ ¬∃ c, Gradient edge label c := by
  have h : ¬Flat edge label := fun f => (by decide : C ≠ z) (f _ _ outside)
  exact ⟨h, fun ⟨_,hc⟩ => h (closed hc)⟩

/-- This particular edge labeling is obstructed. The underlying graph is colorable. -/
theorem graph_colorable : Observes edge 2 := by
  rw [two_coordinates]
  refine ⟨fun i => (outer i,decide (col i % 2 = 0)),?_⟩
  unfold Proper
  decide

end Annulus
end Color
