import RimProbeDecadeOdd

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

def endsOn (f : V → Hue) (a b : V) (c : Hue) :=
  (f a = q0 ∧ f b = c) ∨ (f a = c ∧ f b = q0)

def endSwitch (B : ℕ → V → Hue) (a b : V) :=
  (B 0 a = q3 ∧ B 10 a = q1) ∨
    (endsOn (B 0) a b q1 ∧ endsOn (B 10) a b q3)

lemma Decade.bridge (h : Decade R x p M B) (d : fullFork M R x a)
    (e : omitAt R x a b ∨ omitAt R x b a) (u : forkAt M b 0) :
    endSwitch B a b := by
  obtain ⟨r,t⟩ := h.apart e 0 (by decide)
  have w := (h.apart e 10 (by decide)).1
  have j : B 1 b = q3 :=
    (h.follows 1 (by decide) b t).2.mpr ((h.reads 1 (by decide) b t).mp u.right)
  have l : B 9 b = q1 :=
    (h.follows 8 (by decide) b t).1.mp ((h.reads 4 (by decide) b t).mp u.left)
  obtain ⟨z,g|g⟩ := h.odd_ends d
  · exact .inl ⟨(h.follows 0 (by decide) a d.1).2.mpr g,
      (h.follows 9 (by decide) a d.1).1.mp (z.symm.trans g)⟩
  have a₁ := h.follows 0 (by decide) a d.1
  have b₁ := h.follows 0 (by decide) b t
  have a₂ := h.follows 9 (by decide) a d.1
  have b₂ := h.follows 9 (by decide) b t
  rw [g] at a₁
  rw [j] at b₁
  rw [← z,g] at a₂
  rw [l] at b₂
  right
  constructor
  · exact (by decide : ∀ a b : Hue, a ≠ b →
      ((a = q2 ↔ q0 = q1) ∧ (a = q3 ↔ q0 = q2)) →
      ((b = q2 ↔ q3 = q1) ∧ (b = q3 ↔ q3 = q2)) →
      (a = q0 ∧ b = q1) ∨ (a = q1 ∧ b = q0)) _ _ r a₁ b₁
  exact (by decide : ∀ a b : Hue, a ≠ b →
    ((q0 = q2 ↔ a = q1) ∧ (q0 = q3 ↔ a = q2)) →
    ((q1 = q2 ↔ b = q1) ∧ (q1 = q3 ↔ b = q2)) →
    (a = q0 ∧ b = q3) ∨ (a = q3 ∧ b = q0)) _ _ w a₂ b₂

theorem Decade.drift (h : Decade R x p M B) (d : fullFork M R x a) :
    ∃ b, (omitAt R x a b ∨ omitAt R x b a) ∧ forkAt M b 0 ∧ endSwitch B a b := by
  obtain ⟨b,e,u⟩ := d.2.2 0
  exact ⟨b,e,u,h.bridge d e u⟩

theorem DiskSum.drift (u : DiskSum R x p) (h : Decade R x p M B) :
    ∃ a b, fullFork M R x a ∧ (omitAt R x a b ∨ omitAt R x b a) ∧
      forkAt M b 0 ∧ endSwitch B a b := by
  obtain ⟨a,d⟩ := u.locked h.marks
  obtain ⟨b,e⟩ := h.drift d.complete
  exact ⟨a,b,d.complete,e⟩
end Frontier

end Xinghan.Plane
