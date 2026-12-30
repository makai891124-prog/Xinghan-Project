import RimProbeJointWindow

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {F G : V → Bool} {L : V → ℤ} {A : Fin 5 → V → Bool}

structure DiskSum (R : V → V → Prop) (x : V) (p : Fin 5 → V) : Prop where
  sides : ∀ a b, omitAt R x a b → ∃ v, omitAt R x a v ∧ omitAt R x b v
  flow : ∀ W : V → V → ℤ, (∀ a b, W a b = - W b a) →
    (∀ a b c, omitAt R x a b → omitAt R x b c → omitAt R x c a → faceLine W a b c = 0) →
    (∑ i : Fin 5, W (p i) (p (i+1))) = 0

theorem DiskSum.of_faces {I : Type} [Fintype I] (u v w : I → V)
    (s : ∀ a b, omitAt R x a b → ∃ r, omitAt R x a r ∧ omitAt R x b r)
    (t : ∀ i, omitAt R x (u i) (v i) ∧ omitAt R x (v i) (w i) ∧ omitAt R x (w i) (u i))
    (h : ∀ W : V → V → ℤ, (∀ a b, W a b = - W b a) →
      (∑ i : Fin 5, W (p i) (p (i+1))) = ∑ i, faceLine W (u i) (v i) (w i)) :
    DiskSum R x p where
  sides := s
  flow := by
    intro W k r
    rw [h W k]
    exact Finset.sum_eq_zero (fun i _ => r _ _ _ (t i).1 (t i).2.1 (t i).2.2)

theorem DiskSum.pairBarrier (d : DiskSum R x p) : PairBarrier R x p where
  sides := d.sides
  obstruction := by
    intro F G l r w
    have e := d.flow _ (cutTurn.skew F G) (fun _ _ _ i j k =>
      cutTurn.triangle (w _ _ i) (w _ _ j) (w _ _ k))
    simp only [cutTurn,l,r] at e
    revert e
    decide

theorem DiskSum.five_alternate (d : DiskSum R x p)
    (e : fiveSigns A p) (m : consecutiveBits A R x) :
    ∃ u v, omitAt R x u v ∧ alternateEdge (changesAt A u v) :=
  d.pairBarrier.five_alternate e m
end Frontier

end Xinghan.Plane
