import RimProbeWheel

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Shadow (Seat)
open Shadow.Seat
open Classical
variable {V : Type} {R : V → V → Prop} {S : Finset V} {A : Reduction.Graph V}
variable {x : V} {y : Seat → V} {f : V → Hue} {l : List Ink}


lemma offset_simple {P : Probe} (k : Simple P) (n : ℕ) : Simple (offset n P) := by
  induction n generalizing P with
  | zero => exact k
  | succ _ ih => exact ih (P:=.rotate P) k

lemma one_changed {F : List Ink → Prop} (k : Elementary (changed F) 5) :
    Pass F (hub 2) :=
  root_change (k _ (offset_simple (fan_simple 2) 4)
    ((offset_size _ _).trans (fan_size 2)))

lemma change_of_covers {F : List Ink → Prop} (k : Covers F 5) :
    Elementary (changed F) 5 := by
  intro P i d
  obtain ⟨_,g,a,b,c,x,r,rfl,m,n,j,e⟩ := k (.swap P)
    ⟨by omega,i.legal⟩ d
  exact ⟨a::x::c::r,⟨b,g,m,n,j⟩,e⟩

theorem one_step {F : List Ink → Prop} (k : Elementary F 5) :
    Elementary (changed F) 5 ↔ Covers F 5 :=
  ⟨fun w => (five_exact F).mpr ⟨k,one_changed w⟩,change_of_covers⟩

/-- One-step closure only for the actual family of an embedded wheel. -/
def OneStepGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (d : Neighbours R),
    Drawn R → ∀ (x : V) (y : Seat → V), Fixed.Wheel (asGraph d) x y →
    Elementary (actual (asGraph d) x y) 5 →
      Elementary (changed (actual (asGraph d) x y)) 5

theorem one_step_iff : OneStepGoal ↔ SignGoal := by
  constructor
  · intro sol D _ _ G hp h
    apply (signs_iff hp.planar h).mpr
    by_contra n
    let _ : Fintype (Lands G) := Fintype.ofFinite _
    obtain ⟨R,S,k⟩ := names_failure hp h.plain n
    obtain ⟨x,g,j⟩ := critical_five k
    have b : x ∈ degreeFive R S := Finset.mem_filter.mpr ⟨g,j⟩
    obtain ⟨y,w,p,q⟩ := hypothetical k b
    exact q (one_changed (sol R k.simple k.drawn x y w p))
  intro sol V _ R d e x y w k
  exact change_of_covers ((five_exact _).mpr
    ⟨k,(actual_hub w).mpr (palette_iff.mp (colours_of_signs sol d e))⟩)

theorem real_plane_of_step (sol : OneStepGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (one_step_iff.mp sol)

end Frontier

end Xinghan.Plane
