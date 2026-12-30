import ReadPairs

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Shadow (Seat Ink)
open Shadow.Seat
variable {S : Finset V} {x : V}
open Shadow (Word atSeat)
variable {w : Word} {A : Reduction.Graph V} {y : Seat → V} {f : V → Boundary.Color}

variable {u v a b : Boundary.Color}

/-- Two named colours determine the complementary pair. Only the set and
    the involution matter. We do not prescribe an order on the colours. -/
def mateOne (u v : Boundary.Color) := choose (Kempe.three_miss u v v)
def mateTwo (u v : Boundary.Color) := choose (Kempe.three_miss u v (mateOne u v))

lemma mate_first (u v : Boundary.Color) : mateOne u v ≠ u ∧ mateOne u v ≠ v :=
  ⟨(choose_spec (Kempe.three_miss u v v)).1,(choose_spec (Kempe.three_miss u v v)).2.1⟩

lemma mate_second (u v : Boundary.Color) :
    mateTwo u v ≠ u ∧ mateTwo u v ≠ v ∧ mateTwo u v ≠ mateOne u v :=
  choose_spec (Kempe.three_miss u v (mateOne u v))

lemma mate_cover (uv : u ≠ v) (i : Boundary.Color) :
    i = mateOne u v ∨ i = mateTwo u v ↔ i ≠ u ∧ i ≠ v := by
  obtain ⟨a,b⟩ := mate_first u v
  obtain ⟨c,d,e⟩ := mate_second u v
  have t : Kempe.Distinct id (mateTwo u v) (mateOne u v) u v :=
    ⟨e,c,d,a,b,uv⟩
  constructor
  · rintro (rfl|rfl)
    · exact ⟨a,b⟩
    · exact ⟨c,d⟩
  · rintro ⟨x,y⟩
    rcases t.covers i with h|h|h|h
    · exact Or.inr h
    · exact Or.inl h
    · exact False.elim (x h)
    · exact False.elim (y h)

lemma flip_complement (uv : u ≠ v) (a1 : a ≠ u) (a2 : a ≠ v) (b1 : b ≠ u) (b2 : b ≠ v) :
    Kempe.flip (mateOne u v) (mateTwo u v) a = b ↔ a ≠ b := by
  have n := (mate_second u v).2.2
  rcases (mate_cover uv a).mpr ⟨a1,a2⟩ with rfl|rfl <;>
    rcases (mate_cover uv b).mpr ⟨b1,b2⟩ with rfl|rfl <;>
    simp only [Kempe.flip_left,Kempe.flip_right,n,Ne.symm n,ne_eq,not_false_eq_true,
      not_true_eq_false]

def exchangePair (E : V → V → Prop) (y : Seat → V) (f : V → Boundary.Color) :=
  Kempe.switchAt E f (mateOne (f (y p)) (f (y t))) (mateTwo (f (y p)) (f (y t))) (y q)

def acrossPair (E : V → V → Prop) (y : Seat → V) (f : V → Boundary.Color) :=
  Kempe.Link E f (mateOne (f (y p)) (f (y t))) (mateTwo (f (y p)) (f (y t))) (y q) (y s)

variable {E : V → V → Prop}

lemma exchange_fixed (E : V → V → Prop) {i : V} (hi : f i = f (y p) ∨ f i = f (y t)) :
    exchangePair E y f i = f i := by
  unfold exchangePair Kempe.switchAt
  apply Kempe.paint_out
  intro hit
  obtain ⟨a,b⟩ := mate_first (f (y p)) (f (y t))
  obtain ⟨c,d,_⟩ := mate_second (f (y p)) (f (y t))
  rcases hit.ends with e|e <;> rcases hi with h|h
  · exact a (e.symm.trans h)
  · exact b (e.symm.trans h)
  · exact c (e.symm.trans h)
  · exact d (e.symm.trans h)

lemma exchange_both (E : V → V → Prop) (y : Seat → V) (f : V → Boundary.Color) :
    exchangePair E y (exchangePair E y f) = f := by
  rw [exchangePair,exchange_fixed E (Or.inl rfl),exchange_fixed E (Or.inr rfl)]
  exact Kempe.switchAt_twice _ _ _ _ _

lemma exchange_across (E : V → V → Prop) (y : Seat → V) (f : V → Boundary.Color) :
    acrossPair E y (exchangePair E y f) ↔ acrossPair E y f := by
  rw [acrossPair,exchange_fixed E (Or.inl rfl),exchange_fixed E (Or.inr rfl)]
  exact Kempe.link_switchAt_iff _ _ _ _ _ _ _

end Xinghan.Plane
