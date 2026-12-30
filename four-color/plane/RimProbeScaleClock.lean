import RimProbeScaleWings

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {U W : Fin 5 → Finset V} {i j : Fin 5} {A D : Finset V}

variable {M : V → Fin 5 → Prop} {u : Fin 6 → V}

def equalLoads (R : V → V → Prop) (S : Finset V) (x : V) (B : ℕ → V → Hue) :=
  ∀ i : Fin 5, branchLoad R S (lostTwo (S.erase x) (B (2*i.val+3)) (B (2*i.val+3+10))) =
    branchLoad R S (lostTwo (S.erase x) (B (2*i.val+3+10)) (B (2*i.val+3)))

theorem EvenTape.balance_at (t : EvenTape R x p M B) (z : CriticalNet R S)
    (f : fullFork M R x a) (w : ∀ b, R a b → b ≠ x) (e : equalLoads R S x B) :
    StarTransfer R S a (nearSet S x a B) (farSet S x a B) := by
  obtain ⟨y,j,m⟩ := t.five_neighbours f
  have g (i) : R a (y i) :=
    (m i).1.elim (fun v => v.2.2) (fun v => z.simple.back _ _ v.2.2)
  refine ⟨nearSet.hit (t.rotor f) (z.names _ _ (g 0)).1 f.1,?_,?_,?_,?_,y,j,fun i => ⟨g i,?_⟩⟩
  · intro i
    simp only [nearSet]
    split <;> exact lostTwo.live _ _ _ _
  · intro i
    simp only [farSet]
    split <;> exact lostTwo.live _ _ _ _
  · intro i
    simp only [nearSet,farSet]
    split <;> first | exact e i | exact (e i).symm
  · intro v h
    obtain ⟨i,hv⟩ := t.all_five_again f h (w _ h)
    exact ⟨i,farSet.hit t z f h (w _ h) hv⟩
  exact farSet.hit t z f (g i) (w _ (g i)) (((m i).2.2 i.val).mpr (halfHour.of_val i))

theorem EvenTape.sixteen_moves (t : EvenTape R x p M B) (z : CriticalNet R S)
    (f : fullFork M R x a) (g : FullFan R a u) (w : ∀ b, R a b → b ≠ x)
    (e : equalLoads R S x B) :
    16 ≤ stepMass (nearSet S x a B) (farSet S x a B) ∧
    29 ≤ ∑ i, branchLoad R S (nearSet S x a B i) :=
  (t.balance_at z f w e).sixteen z (g.card z) (t.six_extra z f g w)
end Frontier

end Xinghan.Plane
