import RimProbeTripleMass

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}
variable {R L : V → V → Prop} {x v w y : V} {S K : Finset V} {f : V → Hue}

theorem Saturated.from_diameters (h : Saturated E u T) (v : f ∈ T)
    (a : f (u 1) = f (u 4)) (b : f (u 2) = f (u 5)) :
    0 < tripleMass u T := by
  have z : 0 < weightAt u T (six q0 q1 q2 q3 q1 q2) :=
    h.factor v (palette (f (u 0)) (f (u 1)) (f (u 2)) (f (u 3)))
      (six_ext rfl rfl rfl rfl a b)
  rw [h.test011011] at z
  unfold tripleMass
  rw [← h.complementary]
  exact add_pos_of_nonneg_of_pos (six_nonnegative _ _ _) z

theorem Saturated.short_gap (h : Saturated E u T) (v : f ∈ T)
    (a : f (u 0) = f (u 2)) : 0 < tripleMass u T := by
  obtain ⟨d,e,g,k,l,m⟩ := h.around _ v
  simp only [comp_apply] at d e g k l m
  have n (t) := six_nonnegative u T t
  unfold tripleMass
  by_cases b : f (u 1) = f (u 3)
  · rw [← h.complementary]
    exact add_pos_of_pos_of_nonneg (h.from_lace v a b) (n _)
  by_cases c : f (u 0) = f (u 4)
  · exact add_pos_of_pos_of_nonneg (h.from_triple v a c) (n _)
  by_cases r : f (u 1) = f (u 4)
  · have j : 0 < weightAt u T (six q0 q1 q0 q2 q1 q3) :=
      h.factor v (palette (f (u 0)) (f (u 1)) (f (u 3)) (f (u 5)))
        (six_ext rfl rfl a rfl r rfl)
    rw [h.test000101] at j
    exact add_pos_of_pos_of_nonneg j (n _)
  have p : FourNames (f (u 0)) (f (u 1)) (f (u 3)) (f (u 4)) :=
    ⟨d,fun w => g (a.symm.trans w),c,b,r,k⟩
  rcases four_cover p (f (u 5)) with r|r|r|r
  · exact (m r).elim
  · have t := (h.rot 5).from_lace v r a
    rw [h.laceTurn5] at t
    have q := (h.rot 2).laceTurn3
    rw [turn₆_twice,show (2:Fin 6)+3 = 5 from rfl,h.laceTurn5,
      ← (h.rot 2).opposite_lace,h.laceTurn2] at q
    rw [q] at t
    rw [← h.turn2]
    exact add_pos_of_pos_of_nonneg t (n _)
  · have t : 0 < weightAt u T (six q0 q1 q0 q2 q3 q2) :=
      h.factor v (palette (f (u 0)) (f (u 1)) (f (u 3)) (f (u 4)))
        (six_ext rfl rfl a rfl rfl r.symm)
    rw [← h.turn1]
    exact add_pos_of_nonneg_of_pos (n _) t
  exact (l r.symm).elim

end Frontier

end Xinghan.Plane
