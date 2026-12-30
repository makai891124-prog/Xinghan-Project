import RimProbeArrowDial

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Relation
variable {U : Type} {r : U → U → Prop} {s : U → U} {C : U → Prop} {a b : U}

structure MirrorArrows (r : U → U → Prop) (s : U → U) : Prop where
  invol : Involutive s
  contra : ∀ a b, r a b → r (s b) (s a)

structure Coherent (r : U → U → Prop) (s : U → U) (C : U → Prop) : Prop where
  forwards : ∀ a b, r a b → C a → C b
  excludes : ∀ a, C a → ¬ C (s a)

def splitArrows (r : U → U → Prop) (s : U → U) : Prop :=
  ∃ C, Coherent r s C ∧ ∀ a, C a ∨ C (s a)

def doubleBind (r : U → U → Prop) (s : U → U) :=
  ∃ a, ReflTransGen r a (s a) ∧ ReflTransGen r (s a) a

lemma MirrorArrows.reverse (d : MirrorArrows r s) (e : ReflTransGen r a b) :
    ReflTransGen r (s b) (s a) := by
  induction e with
  | refl => exact .refl
  | tail _ v ih => exact .head (d.contra _ _ v) ih

lemma Coherent.along (d : Coherent r s C) (e : ReflTransGen r a b) (u : C a) : C b := by
  induction e with
  | refl => exact u
  | tail _ v ih => exact d.forwards _ _ v ih

lemma Coherent.add_path (d : MirrorArrows r s) (w : Coherent r s C)
    (i : ¬C (s a)) (e : ¬ ReflTransGen r a (s a)) :
    Coherent r s (fun b => C b ∨ ReflTransGen r a b) := by
  constructor
  · intro v t l
    exact Or.imp (w.forwards v t l) (fun y => y.tail l)
  intro b u v
  rcases u with j|j <;> rcases v with k|k
  · exact w.excludes b j k
  · have p := d.reverse k
    rw [d.invol] at p
    exact i (w.along p j)
  · exact i (w.along (d.reverse j) k)
  exact e (k.trans (d.reverse j))

lemma MirrorArrows.take (d : MirrorArrows r s) (u : ¬doubleBind r s) (a : U) :
    ¬ ReflTransGen r a (s a) ∨ ¬ ReflTransGen r (s a) (s (s a)) := by
  rw [d.invol]
  exact not_and_or.mp (fun ⟨k,l⟩ => u ⟨_,k,l⟩)
end Frontier

end Xinghan.Plane
