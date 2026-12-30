import RimProbeJointXor

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {F G : V → Bool} {L : V → ℤ} {A : Fin 5 → V → Bool}

structure PairBarrier (R : V → V → Prop) (x : V) (p : Fin 5 → V) : Prop where
  sides : ∀ a b, omitAt R x a b → ∃ v, omitAt R x a v ∧ omitAt R x b v
  obstruction : ∀ F G : V → Bool, (∀ j, F (p j) = cutRimA j) →
    (∀ j, G (p j) = cutRimB j) → (∀ a b, omitAt R x a b → apartFields F G a b) → False

lemma FullFan.pairBarrier (h : FullFan R x p) (z : MaximalNet R S) : PairBarrier R x p where
  sides := by
    intro a b e
    obtain ⟨v,⟨l,r⟩,k⟩ := z.other e.2.2 x
    exact ⟨v,⟨e.1,k,l⟩,⟨e.2.1,k,r⟩⟩
  obstruction := fun _ _ => h.square_turn z

lemma consecutiveBits.opposite (m : consecutiveBits A R x) (k : PairBarrier R x p)
    (e : omitAt R x a b) (t : ∀ i, changesAt A a b i = true) :
    ∃ u v, omitAt R x u v ∧ alternateEdge (changesAt A u v) := by
  obtain ⟨v,u,w⟩ := k.sides a b e
  have j (i) : changesAt A a v i ≠ changesAt A b v i :=
    (by decide : ∀ p q u : Bool, (p ^^ q) = true → (p ^^ u) ≠ (q ^^ u))
      (A i a) (A i b) (A i v) (t i)
  rcases steps_opposed (m _ _ u) (m _ _ w) j with y|y
  · exact ⟨_,_,u,y⟩
  exact ⟨_,_,w,y⟩

theorem PairBarrier.five_alternate (h : PairBarrier R x p)
    (e : fiveSigns A p) (m : consecutiveBits A R x) :
    ∃ u v, omitAt R x u v ∧ alternateEdge (changesAt A u v) := by
  by_contra d
  apply h.obstruction _ _ e.rim.1 e.rim.2
  intro a b r
  by_contra t
  obtain ⟨u,w⟩ := not_or.mp t
  have q (i j : Fin 5)
      (l : basedBit p (triField A i j) a ≠ basedBit p (triField A i j) b) :
      (changesAt A a b 0 ^^ changesAt A a b i ^^ changesAt A a b j) = true := by
    rw [← triField.flip,← basedBit.flip p]
    exact (by decide : ∀ i j : Bool, i ≠ j → (i ^^ j) = true) _ _ l
  rcases (m _ _ r).split (q _ _ u) (q _ _ w) with l|l
  · exact d ⟨a,b,r,l⟩
  exact d (m.opposite h r l)

theorem FullFan.five_alternate (h : FullFan R x p) (z : MaximalNet R S)
    (e : fiveSigns A p) (m : consecutiveBits A R x) :
    ∃ u v, omitAt R x u v ∧ alternateEdge (changesAt A u v) :=
  (h.pairBarrier z).five_alternate e m

theorem FullFan.no_five_bits (h : FullFan R x p) (z : MaximalNet R S)
    (e : fiveSigns A p) (m : consecutiveBits A R x)
    (t : ∀ u v, omitAt R x u v → A 4 u ≠ A 4 v ∨ A 0 u ≠ A 0 v) : False := by
  obtain ⟨a,b,w,l⟩ := h.five_alternate z e m
  have q : ∀ i j : Bool, (i ^^ j) = false → i = j := by decide
  exact (t a b w).elim (fun r => r (q _ _ l.2.2)) (fun r => r (q _ _ l.1))
end Frontier

end Xinghan.Plane
