import RimProbeSeatOdd

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

def rotorAt (B : ℕ → V → Hue) (v : V) :=
  ∀ n : ℕ, (B (2*n+2) v = q1 ∧ B (2*n+3) v = q0 ∧ B (2*n+4) v = q3) ∨
    (B (2*n+2) v = q3 ∧ B (2*n+3) v = q2 ∧ B (2*n+4) v = q1)

theorem EvenTape.rotor (h : EvenTape R x p M B) (l : fullFork M R x a) : rotorAt B a := by
  intro n
  have y := h.fork_sides l n
  have z := h.fork_sides l (n+1)
  rw [Nat.mul_succ] at z
  have t := h.follows (2*n+2) a l.1
  have u := h.follows (2*n+3) a l.1
  rcases y with r|r
  · have v : B (2*n+3) a ≠ q1 := fun e =>
      (by decide : q1 ≠ q2) (r.symm.trans (t.1.mpr e))
    have w : B (2*n+3) a ≠ q2 := fun e =>
      (by decide : q1 ≠ q3) (r.symm.trans (t.2.mpr e))
    have m := z.resolve_left (fun e => w (u.1.mpr e))
    have d : B (2*n+3) a ≠ q3 := fun e =>
      (by decide : q3 ≠ q2) (m.symm.trans (u.2.mp e))
    exact .inl ⟨r,(by decide : ∀ b : Hue, b ≠ q1 → b ≠ q2 → b ≠ q3 → b = q0) _ v w d,m⟩
  exact .inr ⟨r,t.2.mp r,u.1.mp (t.2.mp r)⟩

theorem DiskSum.rotor (u : DiskSum R x p) (h : EvenTape R x p M B) :
    ∃ a, fullFork M R x a ∧ rotorAt B a := by
  obtain ⟨a,r⟩ := u.locked h.marks
  exact ⟨a,r.complete,h.rotor r.complete⟩

theorem FullFan.rotor (u : FullFan R x p) (z : MaximalNet R S) (h : EvenTape R x p M B) :
    ∃ a, fullFork M R x a ∧ rotorAt B a := by
  obtain ⟨a,r⟩ := u.locked z h.marks
  exact ⟨a,r.complete,h.rotor r.complete⟩
end Frontier

end Xinghan.Plane
