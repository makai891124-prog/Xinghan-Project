import RimProbeOrbitFloor

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable [Fintype I] {D : (I → Hue) → Prop} {price : (I → Hue) → ℤ}
variable {U : Finset I} {q : Hue}

def mixedFor (b : Bool) (P : I → I → Prop) (w : I → Hue) (c : Hue) : Prop :=
  ∃ i j, P i j ∧ w i = c ∧ w j = invert b c

omit [LinearOrder I] in
lemma flipped_partner {c d : Hue} (h : lane b c = lane b d) (t : d ≠ c) : d = invert b c := by
  have e : ∀ (b : Bool) (c d : Hue), lane b c = lane b d → d ≠ c → d = invert b c := by
    decide
  exact e b c d h t

omit [LinearOrder I] in
theorem mixed_iff (g : ∀ ⦃i j⦄, P i j → lane b (w i) = lane b (w j)) (c : Hue) :
    mixedFor b P w c ↔
      ∀ U ∈ selections P, ∃ i, untilAt b (· ∈ U) w i = c := by
  constructor
  · rintro ⟨i,j,h,m,k⟩ U r
    by_cases y : i ∈ U
    · have a := in_selections.mp r h y
      exact ⟨j,by simp [untilAt,a,k,invert_twice]⟩
    exact ⟨i,by simp [untilAt,y,m]⟩
  intro v
  by_contra r
  let U := Finset.univ.filter (fun i => w i = c)
  have d (i) : i ∈ U ↔ w i = c := by simp [U]
  have l : U ∈ selections P := by
    apply in_selections.mpr
    intro i j k e
    have a := (d i).mp e
    apply (d j).mpr
    by_contra f
    exact r ⟨i,j,k,a,flipped_partner (a ▸ g k) f⟩
  obtain ⟨i,x⟩ := v U l
  have o : ∀ (b : Bool) (c : Hue), invert b c ≠ c := by decide
  by_cases y : w i = c
  · rw [untilAt,ite_eq_left ((d i).mpr y),y] at x
    exact o b c x
  rw [untilAt,ite_eq_right (mt (d i).mp y)] at x
  exact y x

omit [LinearOrder I] in
theorem all_mixed (g : ∀ ⦃i j⦄, P i j → lane b (w i) = lane b (w j)) :
    (∀ c, mixedFor b P w c) ↔
      ∀ U ∈ selections P, Surjective (untilAt b (· ∈ U) w) := by
  exact ⟨fun e U v c => (mixed_iff g c).mp (e c) U v,fun h c => (mixed_iff g c).mpr
    fun U v => h U v c⟩

end Frontier

end Xinghan.Plane
