import RimProbeSixSector

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}
variable {R L : V → V → Prop} {x v w y : V} {S K : Finset V} {f : V → Hue}

/-- The total mass of the even and odd triple. -/
def tripleMass (u : Fin 6 → V) (T : Tables V) := weightAt u T (six q0 q1 q0 q2 q0 q3) + weightAt u T (six q0 q1 q2 q1 q3 q1)

lemma six_nonnegative (u : Fin 6 → V) (T : Tables V) (t : Six) :
    0 ≤ weightAt u T t := Int.natCast_nonneg _

lemma Saturated.factor {w : Six} (h : Saturated E u T) (v : f ∈ T)
    (p : Hue → Hue) (q : p ∘ w = f ∘ u) : 0 < weightAt u T w := by
  have a : Surjective p := by
    intro c
    obtain ⟨i,d⟩ := h.full _ v c
    exact ⟨w i,(congrFun q i).trans d⟩
  let σ := Equiv.ofBijective p (Finite.surjective_iff_bijective.mp a)
  rw [h.rename_eq σ w]
  exact six_pos.mpr ⟨f,v,q.symm⟩

lemma Saturated.triple_turn (h : Saturated E u T) :
    tripleMass (turn₆ u 1) T = tripleMass u T := by
  have q := h.next.trioTurn1
  rw [turn₆_twice,show (1:Fin 6)+1 = 2 from rfl,h.trioTurn2] at q
  unfold tripleMass
  rw [h.trioTurn1,← q,add_comm]

lemma Saturated.triple_shift (h : Saturated E u T) (s : Fin 6) :
    tripleMass (turn₆ u s) T = tripleMass u T := by
  have step (j : Fin 6) (d : tripleMass (turn₆ u j) T = tripleMass u T) :
      tripleMass (turn₆ u (j+1)) T = tripleMass u T := by
    rw [← turn₆_twice,(h.rot j).triple_turn,d]
  have z := h.triple_turn
  match s with
  | 0 => rw [turn₆_zero]
  | 1 => exact z
  | 2 => exact step 1 z
  | 3 => exact step 2 (step 1 z)
  | 4 => exact step 3 (step 2 (step 1 z))
  | 5 => exact step 4 (step 3 (step 2 (step 1 z)))

lemma Saturated.from_lace (h : Saturated E u T) (v : f ∈ T)
    (a : f (u 0) = f (u 2)) (b : f (u 1) = f (u 3)) :
    0 < weightAt u T (six q0 q1 q0 q1 q2 q3) :=
  h.factor v (palette (f (u 0)) (f (u 1)) (f (u 4)) (f (u 5)))
    (six_ext rfl rfl a b rfl rfl)

lemma Saturated.from_nested (h : Saturated E u T) (v : f ∈ T)
    (a : f (u 1) = f (u 5)) (b : f (u 2) = f (u 4)) :
    0 < weightAt u T (six q0 q1 q2 q3 q2 q1) :=
  h.factor v (palette (f (u 0)) (f (u 1)) (f (u 2)) (f (u 3)))
    (six_ext rfl rfl rfl rfl b a)

lemma Saturated.from_triple (h : Saturated E u T) (v : f ∈ T)
    (a : f (u 0) = f (u 2)) (b : f (u 0) = f (u 4)) :
    0 < weightAt u T (six q0 q1 q0 q2 q0 q3) :=
  h.factor v (palette (f (u 0)) (f (u 1)) (f (u 3)) (f (u 5)))
    (six_ext rfl rfl a rfl b rfl)

end Frontier

end Xinghan.Plane
