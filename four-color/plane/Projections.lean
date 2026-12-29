import Frames3

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {R I : Type} {p q r : I → Digit} {a b : Digit}


lemma axis_left (h : SignedFrame p q r) {i} (e : q i = 0) : p i = 0 := by
  have he : -(p i*p i)+q i*q i+r i*r i = 1 := h i
  rw [e,mul_zero,add_zero] at he
  exact zero_alone _ _ he

lemma axis_right (h : SignedFrame p q r) {i} (e : r i = 0) : p i = 0 := by
  have he : -(p i*p i)+q i*q i+r i*r i = 1 := h i
  rw [e,mul_zero,add_zero] at he
  exact zero_alone _ _ he

lemma corner_through (x y z : Digit) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ a b : Digit, a ≠ 0 ∧ b ≠ 0 ∧ x+y*a+z*b = 0 := by
  let d : Digit := if x = 0 then 1 else x
  let e : Digit := if x = 0 then -1 else x
  have hd : d ≠ 0 := by unfold d;split;decide;assumption
  have he : e ≠ 0 := by unfold e;split;decide;assumption
  refine ⟨y*d,z*e,units _ _ hy hd,units _ _ hz he,?_⟩
  rw [sign_inverse _ _ hy,sign_inverse _ _ hz]
  by_cases t : x = 0
  · simp [d,e,t]
  · simp only [d,e,ite_eq_right t]
    exact (show ∀ k : Digit, k+k+k = 0 by decide) _

/-- Six observed types obstruct every single global linear projection.
    No assertion is made about data outside the given span. -/
theorem every_sheet_fails (h : SignedFrame p q r) (six : AllSix p q r) (x y z : Digit) :
    ∃ i, sheet p q r x y z i = 0 := by
  obtain ⟨⟨s,es⟩,⟨t,et⟩,hq⟩ := six
  by_cases hy : y = 0
  · exact ⟨t,by simp [sheet,hy,et,axis_right h et]⟩
  by_cases hz : z = 0
  · exact ⟨s,by simp [sheet,hz,es,axis_left h es]⟩
  obtain ⟨a,b,ha,hb,e⟩ := corner_through x y z hy hz
  obtain ⟨i,_,qi,ri⟩ := hq a b ha hb
  refine ⟨i,?_⟩
  rw [sheet,qi,ri,←mul_assoc,←mul_assoc,←add_mul,←add_mul,e,zero_mul]

theorem projection_iff (h : SignedFrame p q r) :
    (∃ x y z, Live (sheet p q r x y z)) ↔ ¬ AllSix p q r := by
  constructor
  · rintro ⟨x,y,z,hv⟩ six
    obtain ⟨i,ei⟩ := every_sheet_fails h six x y z
    exact hv i ei
  · intro hn
    by_contra bad
    apply hn
    have hole (x y z : Digit) : ∃ i, sheet p q r x y z i = 0 := by
      by_contra ne
      exact bad ⟨x,y,z,fun i hi => ne ⟨i,hi⟩⟩
    obtain ⟨s,es⟩ := hole 0 1 0
    obtain ⟨t,et⟩ := hole 0 0 1
    refine ⟨⟨s,by simpa [sheet] using es⟩,⟨t,by simpa [sheet] using et⟩,?_⟩
    intro a b ha hb
    obtain ⟨i,ei⟩ := hole 1 a b
    exact ⟨i,(signed_zero h ha hb).mp ei⟩

variable [Fintype I] {A : R → I → Digit}

theorem blend_solves (hp : Quiet A p) (hq : Quiet A q) (hr : Quiet A r)
    (h : SignedFrame p q r) (miss : ¬ AllSix p q r) : ∃ v, Quiet A v ∧ Live v := by
  obtain ⟨x,y,z,hv⟩ := (projection_iff h).mpr miss
  exact ⟨_,hp.blend hq hr x y z,hv⟩

theorem span_obstruction (h : SignedFrame p q r) (hp : Quiet A p) (hq : Quiet A q)
    (hr : Quiet A r) (hs : ∀ v, Quiet A v → ∃ x y z, v = sheet p q r x y z) :
    (∃ v, Quiet A v ∧ Live v) ↔ ¬ AllSix p q r := by
  refine ⟨?_,blend_solves hp hq hr h⟩
  rintro ⟨v,hv,hu⟩
  obtain ⟨x,y,z,e⟩ := hs v hv
  exact (projection_iff h).mp ⟨x,y,z,e ▸ hu⟩

end Xinghan.Plane
