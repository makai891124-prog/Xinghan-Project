import RimProbeArrowSplit

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Relation Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b : V} {p q y : Fin 5 → V} {S : Finset V}
variable {F H B : ℕ → V → Hue} {n : ℕ} {β : Fin 5 → Bool}
variable {A : Time → V → Bool → Hue}

abbrev SlotLit (V : Type) := (Time × V) × Bool

def flipLit (u : SlotLit V) : SlotLit V := (u.1,!u.2)

def readLit (A : Time → V → Bool → Hue) (u : SlotLit V) : Hue :=
  A u.1.1 u.1.2 u.2

def clashFrom (R : V → V → Prop) (x : V) (A : Time → V → Bool → Hue)
    (u v : SlotLit V) : Prop :=
  (u.1.1 = v.1.1 ∧ omitAt R x u.1.2 v.1.2 ∧ readLit A u = readLit A v) ∨
    (u.1.1+1 = v.1.1 ∧ u.1.2 = v.1.2 ∧ u.1.2 ≠ x ∧
      ¬tonePair (readLit A u) (readLit A v))

def onGrid (R : V → V → Prop) (x : V) (A : Time → V → Bool → Hue)
    (u v : SlotLit V) : Prop :=
  clashFrom R x A u (flipLit v) ∨ clashFrom R x A (flipLit v) u

def gridLock (p : Fin 5 → V) (A : Time → V → Bool → Hue) :=
  ∀ t i s, A t (ringShift p (tickAt t) i) s = lockB i

theorem flipLit.twice (u : SlotLit V) : flipLit (flipLit u) = u := by
  simp [flipLit]

theorem flipLit.ne (u : SlotLit V) : u ≠ flipLit u := by
  intro e
  have w : u.2 = !u.2 := congrArg Prod.snd e
  cases t : u.2 <;> simp [t] at w

theorem mirror_grid (R : V → V → Prop) (x : V) (A : Time → V → Bool → Hue) :
    MirrorArrows (onGrid R x A) flipLit := by
  refine ⟨flipLit.twice,fun u v e => ?_⟩
  unfold onGrid
  rw [flipLit.twice]
  exact e.symm

lemma splitArrows.grid (u : splitArrows (onGrid R x A) flipLit) :
    ∃ z : Time → V → Bool, ∀ t a w b,
      ¬ clashFrom R x A ((t,a),z t a) ((w,b),z w b) := by
  obtain ⟨C,c,d⟩ := u
  have m (t : Time) (a : V) : ∃ s, C ((t,a),s) := by
    rcases d ((t,a),false) with l|l
    · exact ⟨false,l⟩
    exact ⟨true,l⟩
  choose z e using m
  refine ⟨z,fun t a w b i => c.excludes _ (e w b) (c.forwards _ _ ?_ (e t a))⟩
  exact .inl (by rw [flipLit.twice]; exact i)
end Frontier

end Xinghan.Plane
