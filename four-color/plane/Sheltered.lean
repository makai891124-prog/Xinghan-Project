import RepairFault

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}
open Fin.CommRing
variable {E H : Finset (V × V)}

/-- Every edge touches P. With three colours, keeping any two meets this condition. -/
def touchesAll (E : Finset (V × V)) (P : V → Prop) :=
  ∀ j l, Kempe.Adj (byList E) j l → P j ∨ P l

def heldStill (E : Finset (V × V)) (P U : V → Prop) :=
  ∀ j l, Kempe.Adj (byList E) j l → P j → P l → (U j ↔ U l)

/-- If the centre and the point both survive removal of an independent
    set, no cut in the surviving graph can separate them. -/
def sheltered (E : Finset (V × V)) (b j : V) :=
  ∀ P U, touchesAll E P → heldStill E P U → P b → P j → (U b ↔ U j)

lemma centre_sheltered (b : V) (E : Finset (V × V)) : sheltered E b b :=
  fun _ _ _ _ _ _ => Iff.rfl

lemma adjacent_sheltered {j : V} (h : Kempe.Adj (byList E) b j) : sheltered E b j :=
  fun _ _ _ h' => h' _ _ h

/-- Grow past an edge already in the region, including any triangles
    on that edge. No embedding is needed. -/
theorem expand_shelter (r : sheltered E b x) (s : sheltered E b y)
    (edge : Kempe.Adj (byList E) x y) (l : Kempe.Adj (byList E) x i)
    (m : Kempe.Adj (byList E) y i) : sheltered E b i := by
  intro P U c d p q
  exact (c _ _ edge).elim
    (fun u => (r P U c d p u).trans (d _ _ l u q))
    (fun v => (s P U c d p v).trans (d _ _ m v q))

def inShelter (E : Finset (V × V)) (a j l : V) := sheltered E a j ∧ sheltered E a l

/-- New conditions may involve either end. They must use a common centre
    for both endpoints of each new edge. -/
structure ExtraTests (E H : Finset (V × V)) (a b : V) : Prop where
  incl : E ⊆ H
  extra : ∀ e ∈ H, e ∈ E ∨ inShelter E a e.1 e.2 ∨ inShelter E b e.1 e.2

lemma in_one_shelter {U : V → Prop} (r : inShelter E b x y)
    (p : touchesAll E P) (q : heldStill E P U) (t : P b) (u : P x) (v : P y) : U x ↔ U y :=
  (r.1 P U p q t u).symm.trans (r.2 P U p q t v)

lemma extra_still {U : V → Prop} (h : ExtraTests E H a b)
    (p : touchesAll E P) (q : heldStill E P U) (u : P a) (v : P b) : heldStill H P U := by
  have step (x y : V) (e : (x,y) ∈ H) (tx : P x) (ty : P y) : U x ↔ U y := by
    rcases h.extra (x,y) e with g|g|g
    · exact q x y (.inl g) tx ty
    · exact in_one_shelter g p q u tx ty
    · exact in_one_shelter g p q v tx ty
  intro x y r tx ty
  exact r.elim (fun l => step x y l tx ty) (fun l => (step y x l ty tx).symm)

end Xinghan.Plane
