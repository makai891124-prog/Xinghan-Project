import RimProbeSeatSpokes

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

variable {m : ℕ}

lemma hitsAgain.shift_ne (r : hitsAgain (fromTick B n) m a) :
    B (n+(2*m+3)) a ≠ B (n+(2*m+3)+10) a := by
  simpa only [fromTick,Nat.add_assoc] using r.ne

variable [Fintype V]

theorem dialRun.fork_interior (b : dialRun (holes R x) p (afterJoint q) x β B)
    (t : EvenTape R x p M (fromTick B n)) (f : fullFork M R x a) :
    insideTwo R x p a := by
  have y := (t.rotor f).odd_ten 0
  have w : hitsAgain (fromTick B n) 0 a := y
  refine ⟨f.1,fun i r => ?_,fun i r => ?_⟩
  · subst a
    exact w.shift_ne (b.ten_rim _ _).1
  obtain ⟨m,l⟩ := t.neighbours_move f (.inr ⟨t.present i,f.1,r⟩)
  exact l.shift_ne (b.ten_rim _ _).1

theorem FullFan.moving_star
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) :
    ∃ n a, (n = 0 ∨ n = 5) ∧ insideTwo R x p a ∧ rotorAt (fromTick B n) a ∧
      (∀ v, R a v → ∃ m, hitsAgain (fromTick B n) m v) ∧
      ∃ y : Fin 5 → V, Injective y ∧ ∀ i, R a (y i) ∧
        ∀ m, (hitsAgain (fromTick B n) m (y i) ↔ halfHour m = i) := by
  obtain ⟨n,r,t⟩ := h.even_start z k c d b
  obtain ⟨a,f,o⟩ := h.rotor z t
  have w := b.fork_interior t f
  obtain ⟨y,j,m⟩ := t.five_neighbours f
  refine ⟨n,a,r,w,o,?_,y,j,fun i => ⟨?_,(m i).2.2⟩⟩
  · intro v e
    have u : v ≠ x := by
      rintro rfl
      obtain ⟨i,l⟩ := h.full _ (z.simple.back _ _ e)
      exact w.2.1 i l.symm
    exact t.neighbours_move f (.inl ⟨f.1,u,e⟩)
  exact (m i).1.elim (fun v => v.2.2) (fun v => z.simple.back _ _ v.2.2)

theorem FullFan.deep_star
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B)
    (r : ∀ i, (friends R S (p i)).card ≤ 6) :
    ∃ a, insideTwo R x p a ∧ ∀ v, R a v → insideTwo R x p v := by
  obtain ⟨n,a,_,w,_,t,_⟩ := h.moving_star z k c d b
  refine ⟨a,w,fun v e => ?_⟩
  obtain ⟨m,y⟩ := t v e
  have l : v ≠ x := by
    rintro rfl
    obtain ⟨i,j⟩ := h.full _ (z.simple.back _ _ e)
    exact w.2.1 i j.symm
  refine ⟨l,fun i u => ?_,fun i u => y.shift_ne (h.low_fixed z k d b c (r i) _ _ l u)⟩
  subst v
  exact y.shift_ne (b.ten_rim _ _).1
end Frontier

end Xinghan.Plane
