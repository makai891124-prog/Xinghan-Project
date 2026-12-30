import RimProbeDuoHits

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {U W : Fin 5 → Finset V} {i j : Fin 5} {A D : Finset V}

lemma lostTwo.live (S : Finset V) (x : V) (f g : V → Hue) :
    lostTwo (S.erase x) f g ⊆ S :=
  fun _ t => (Finset.mem_erase.mp (Finset.mem_filter.mp t).1).2

variable [Fintype V]

theorem FullFan.star_transfer
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) :
    ∃ n a, (n = 0 ∨ n = 5) ∧ insideTwo R x p a ∧ rotorAt (fromTick B n) a ∧
      StarTransfer R S a (nearSet S x a (fromTick B n)) (farSet S x a (fromTick B n)) := by
  obtain ⟨n,r,t⟩ := h.even_start z k c d b
  obtain ⟨a,f,o⟩ := h.rotor z t
  have w := b.fork_interior t f
  obtain ⟨y,j,m⟩ := t.five_neighbours f
  have g (i) : R a (y i) :=
    (m i).1.elim (fun v => v.2.2) (fun v => z.simple.back _ _ v.2.2)
  have u (v) (e : R a v) : v ≠ x := by
    rintro rfl
    obtain ⟨i,l⟩ := h.full _ (z.simple.back _ _ e)
    exact w.2.1 i l.symm
  refine ⟨n,a,r,w,o,nearSet.hit o (z.names _ _ (g 0)).1 w.1,?_,?_,?_,?_,y,j,fun i => ⟨g i,?_⟩⟩
  · intro i
    simp only [nearSet]
    split <;> exact lostTwo.live _ _ _ _
  · intro i
    simp only [farSet]
    split <;> exact lostTwo.live _ _ _ _
  · intro i
    have e := h.branch_sync z k c d b (n+(2*i.val+3))
    simp only [nearSet,farSet,fromTick,← Nat.add_assoc]
    simp only [← Nat.add_assoc] at e
    split <;> first | exact e | exact e.symm
  · intro v e
    obtain ⟨i,hv⟩ := t.all_five_again f e (u _ e)
    exact ⟨i,farSet.hit t z.toCriticalNet f e (u _ e) hv⟩
  exact farSet.hit t z.toCriticalNet f (g i) (u _ (g i))
    (((m i).2.2 i.val).mpr (halfHour.of_val i))

theorem FullFan.twelve_moves
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) :
    ∃ n a, (n = 0 ∨ n = 5) ∧ insideTwo R x p a ∧ rotorAt (fromTick B n) a ∧
      let L := nearSet S x a (fromTick B n)
      let J := farSet S x a (fromTick B n)
      12 ≤ ∑ i, ((L i).card + (J i).card) ∧ 21 ≤ ∑ i, branchLoad R S (L i) := by
  obtain ⟨n,a,r,w,o,t⟩ := h.star_transfer z k c d b
  exact ⟨n,a,r,w,o,t.minimum z⟩
end Frontier

end Xinghan.Plane
