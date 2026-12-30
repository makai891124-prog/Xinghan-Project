import RimProbeShortGap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}
variable {R L : V → V → Prop} {x v w y : V} {S K : Finset V} {f : V → Hue}

theorem Saturated.triple_positive (h : Saturated E u T) (v : T.Nonempty) :
    0 < tripleMass u T := by
  obtain ⟨f,v⟩ := v
  by_cases q : ∃ i, f (turn₆ u i 0) = f (turn₆ u i 2)
  · obtain ⟨i,b⟩ := q
    rw [← h.triple_shift i]
    exact (h.rot i).short_gap v b
  have b (i) : f (turn₆ u i 0) ≠ f (turn₆ u i 2) := fun e => q ⟨i,e⟩
  have b02 : f (u 0) ≠ f (u 2) := b 0
  have b13 : f (u 1) ≠ f (u 3) := b 1
  have b24 : f (u 2) ≠ f (u 4) := b 2
  have b35 : f (u 3) ≠ f (u 5) := b 3
  have b40 : f (u 4) ≠ f (u 0) := b 4
  have b51 : f (u 5) ≠ f (u 1) := b 5
  obtain ⟨d,e,g,k,l,m⟩ := h.around _ v
  simp only [comp_apply] at d e g k l m
  by_cases a : f (u 0) = f (u 3)
  · by_cases r : f (u 1) = f (u 4)
    · rw [← h.triple_shift 5]
      exact (h.rot 5).from_diameters v a r
    have p : FourNames (f (u 0)) (f (u 1)) (f (u 2)) (f (u 4)) :=
      ⟨d,b02,b40.symm,e,r,b24⟩
    have u5 := (((four_cover p (f (u 5))).resolve_left m).resolve_left b51).resolve_right l.symm
    rw [← h.triple_shift 1]
    exact (h.rot 1).from_diameters v u5.symm a.symm
  have p : FourNames (f (u 0)) (f (u 1)) (f (u 2)) (f (u 3)) :=
    ⟨d,b02,a,e,b13,g⟩
  have u4 := ((four_cover p (f (u 4))).resolve_left b40).resolve_right
    (not_or.mpr ⟨b24.symm,k.symm⟩)
  have u5 := (((four_cover p (f (u 5))).resolve_left m).resolve_left b51).resolve_right b35.symm
  exact h.from_diameters v u4.symm u5.symm

theorem Saturated.some_lace (h : Saturated E u T) (v : T.Nonempty) :
    0 < weightAt u T (six q0 q1 q0 q1 q2 q3) ∨ 0 < weightAt u T (six q0 q1 q2 q1 q2 q3) ∨
      0 < weightAt u T (six q0 q1 q2 q3 q2 q3) := by
  have t := h.triple_positive v
  unfold tripleMass at t
  rw [← h.triangle_sum] at t
  omega

end Frontier

end Xinghan.Plane
