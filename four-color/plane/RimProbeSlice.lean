import RimProbeCorner

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V I : Type} [LinearOrder I] {E : Finset (V × V)} {T : Tables V}
variable {u : I → V} {P : I → I → Prop} {t : I → Hue} {L : I → Prop} {f : V → Hue}
variable {a b i j k l : I}

structure Lines (t : I → Hue) (P : I → I → Prop) : Prop where
  disk : DiskOrder P
  bit : ∀ {i j}, P i j → (t i).1 = (t j).1

def stripInside (t : I → Hue) (a b : I) (i : I) :=
  a < i ∧ i < b ∧ (t i).1 ≠ (t a).1

/-- A connection between two positions separates the complementary
    colours on the interior of that interval from the exterior. -/
theorem Lines.inside (z : Lines t P) (e : P a b) :
    whole P (stripInside t a b) := by
  intro i j h g
  obtain ⟨v,w,d⟩ := g
  have s : (t j).1 ≠ (t a).1 := (z.bit h) ▸ d
  have m : a < j := by
    rcases lt_trichotomy j a with x|rfl|x
    · exact (s (z.bit (z.disk.flat x v w (z.disk.eqv.symm h) e))).elim
    · exact (s rfl).elim
    exact x
  have n : j < b := by
    rcases lt_trichotomy j b with x|rfl|x
    · exact x
    · exact (s (z.bit e).symm).elim
    exact (d (z.bit (z.disk.flat v w x e h)).symm).elim
  exact ⟨m,n,s⟩

omit [LinearOrder I] in
lemma closed_union {M : I → Prop} (p : whole P L) (q : whole P M) :
    whole P (fun i => L i ∨ M i) :=
  fun _ _ e d => d.imp (p e) (q e)

omit [LinearOrder I] in
lemma closed_complement (z : Equivalence P) (p : whole P L) : whole P (fun i => ¬ L i) :=
  fun _ _ e d t => d (p (z.symm e) t)

lemma Lines.whole_colour (z : Lines t P) (v : Bool) :
    whole P (fun i => (t i).1 = v) := fun _ _ e d => (z.bit e).symm.trans d

def interiorUnion (u : I → V) (E : Finset (V × V)) (f : V → Hue) (L : I → Prop) (v : V) :=
  ∃ i, L i ∧ sameChain E (firstMap f) (u i) v

omit [LinearOrder I] in
lemma union_whole (u : I → V) (E : Finset (V × V)) (f : V → Hue) (L : I → Prop) :
    whole (sameChain E (firstMap f)) (interiorUnion u E f L) := by
  rintro v w h ⟨i,k,d⟩
  exact ⟨i,k,connect_trans d h⟩

theorem line_space (z : diskOrderOn E u) (m : Flexible E T) (h : f ∈ T) (r : f ∘ u = t) :
    ∃ P, Lines t P ∧ ∀ L, whole P L → ∃ g ∈ T, g ∘ u = untilAt false L t := by
  subst t
  let S := fun i j => sameChain E (firstMap f) (u i) (u j)
  refine ⟨S,⟨z _ (Finset.filter_subset _ _),fun k => chain_value (p:=firstMap f) k⟩,?_⟩
  intro L p
  let D := interiorUnion u E f L
  have a (i : I) : D (u i) ↔ L i := by
    constructor
    · rintro ⟨j,l,t⟩
      exact p t l
    exact fun t => ⟨i,t,connect_refl _⟩
  refine ⟨_,m false _ h D (union_whole u E f L),?_⟩
  funext i
  simp only [comp_apply,untilAt,a]

end Frontier

end Xinghan.Plane
