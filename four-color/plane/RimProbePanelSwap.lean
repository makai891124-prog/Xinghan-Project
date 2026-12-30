import RimProbeGaugeAnchor

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable {γ δ η : Fin 5 → Bool}

variable {M : (Fin 5 → Bool) → ℤ}

def keepEnds (p : Fin 5 → V) (v : V) := v = p 0 ∨ v = p 4

def exchange13 : Hue ≃ Hue :=
  perm6 q0 q3 q2 q1 (palette q0 q3 q2 q1) ⟨rfl,rfl,rfl,rfl⟩

def outChange (p : Fin 5 → V) (f : V → Hue) (v : V) :=
  if keepEnds p v then f v else exchange13 (f v)

def only02 (R : V → V → Prop) (x : V) (p : Fin 5 → V) (f : V → Hue) :=
  ∀ a b, keepEnds p a → ¬keepEnds p b → omitAt R x a b → marked02 f b

lemma outChange_back (p : Fin 5 → V) (f : V → Hue) : outChange p (outChange p f) = f := by
  funext v
  unfold outChange
  split
  · rfl
  exact (by decide : ∀ c, exchange13 (exchange13 c) = c) _

lemma outChange_fixed (u : marked02 f v) : outChange p f v = f v := by
  unfold outChange
  split
  · rfl
  rcases u with e|e <;> rw [e] <;> rfl

lemma only02.apply (w : only02 R x p f) : only02 R x p (outChange p f) := by
  intro i j a b c
  have r := w i j a b c
  unfold marked02
  rw [outChange_fixed r]
  exact r

variable [Fintype V]

theorem only02.proper (w : only02 R x p f) (z : Neighbours R)
    (u : f ∈ holes R x) : outChange p f ∈ holes R x := by
  apply rim_rows.mpr
  intro a b l
  have m := rim_rows.mp u l
  by_cases i : keepEnds p a
  · by_cases j : keepEnds p b
    · simpa only [outChange,ite_eq_left i,ite_eq_left j] using m
    rw [outChange_fixed (w _ _ i j l),outChange,ite_eq_left i]
    exact m
  by_cases j : keepEnds p b
  · have r := w _ _ j i ⟨l.2.1,l.1,z.back _ _ l.2.2⟩
    rw [outChange_fixed r,outChange,ite_eq_left j]
    exact m
  simpa only [outChange,ite_eq_right i,ite_eq_right j] using (fun y => m (exchange13.injective y) : exchange13 (f a) ≠ exchange13 (f b))
end Frontier

end Xinghan.Plane
