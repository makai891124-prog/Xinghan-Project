import RimProbeScaleClock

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

variable [Fintype V]

theorem FullFan.transfer_limits
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) :
    ∃ n a, (n = 0 ∨ n = 5) ∧ insideTwo R x p a ∧ rotorAt (fromTick B n) a ∧
      let U := nearSet S x a (fromTick B n)
      let W := farSet S x a (fromTick B n)
      let m := stepMass U W
      ((friends R S a).card = 6 → 16 ≤ m ∧ 29 ≤ ∑ i, branchLoad R S (U i)) ∧
      (7 ≤ (friends R S a).card → 13 ≤ m) ∧
      ((friends R S a).card = 5 → (∀ v, R a v → (friends R S v).card ≤ 7) → 14 ≤ m) ∧
      (m ≤ 12 → (friends R S a).card = 5 ∧ ∃ b c, R a b ∧ R a c ∧ b ≠ c ∧
        8 ≤ (friends R S b).card ∧ 8 ≤ (friends R S c).card) := by
  obtain ⟨n,r,t⟩ := h.even_start z k c d b
  obtain ⟨a,f,o⟩ := h.rotor z t
  have w := b.fork_interior t f
  have u (v) (e : R a v) : v ≠ x := by
    rintro rfl
    obtain ⟨i,l⟩ := h.full _ (z.simple.back _ _ e)
    exact w.2.1 i l.symm
  have l : equalLoads R S x (fromTick B n) := by
    intro i
    have e := h.branch_sync z k c d b (n+(2*i.val+3))
    simpa only [fromTick,Nat.add_assoc] using e
  have m := t.balance_at z.toCriticalNet f u l
  have v := m.first _ (m.root 0)
  have s (j : (friends R S a).card = 6) :=
    t.sixteen_moves z.toCriticalNet f (Classical.choose_spec (z.fan v j)) u l
  refine ⟨n,a,r,w,o,s,m.seven_plus z.toCriticalNet,m.fourteen z,?_⟩
  intro y
  have q : (friends R S a).card = 5 := by
    have g := at_least_five z.toCriticalNet v
    have k := m.seven_plus z.toCriticalNet
    by_cases j : (friends R S a).card = 6
    · have l := (s j).1
      omega
    by_contra h
    have x := k (by omega)
    omega
  exact ⟨q,m.tight_two z q y⟩
end Frontier

end Xinghan.Plane
