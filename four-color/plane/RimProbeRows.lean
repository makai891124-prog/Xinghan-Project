import RimProbeExact
import SpinGap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Shadow (Seat)
open Shadow.Seat
open Classical
variable {V : Type} {R : V → V → Prop} {S : Finset V} {A : Reduction.Graph V}
variable {x : V} {y : Seat → V} {f : V → Hue} {l : List Ink}


def paint : Hue ≃ Ink := Fintype.equivFinOfCardEq (by simp [Hue,Boundary.Color])

def display (y : Seat → V) (f : V → Hue) : List Ink :=
  [paint (f (y p)),paint (f (y q)),paint (f (y r)),paint (f (y s)),paint (f (y t))]

def actual (A : Reduction.Graph V) (x : V) (y : Seat → V) (l : List Ink) :=
  ∃ f, Fixed.Good A x f ∧ display y f = l

lemma visible (k : Fixed.Wheel A x y) (h : Fixed.Good A x f) :
    clean (actual A x y) (display y f) := by
  have d (i) : y i ≠ x := ((undirected_graph A).diff _ _ (k.spoke i)).symm
  have j (i) : paint (f (y i)) ≠ paint (f (y (Shadow.next i))) :=
    paint.injective.ne (h _ _ ⟨k.ring i,d _,d _⟩)
  exact ⟨⟨_,h,rfl⟩,j p,j q,j r,j s,j t⟩

lemma vacancy_iff : room (display y f) ↔ Vacancy (f ∘ y) := by
  constructor
  · rintro ⟨c,h⟩
    refine ⟨paint.symm c,?_⟩
    intro i k
    have e : paint (f (y i)) = c := paint.eq_symm_apply.mp k
    apply h
    cases i <;> simp [display,e]
  rintro ⟨c,h⟩
  refine ⟨paint c,?_⟩
  simp only [display,List.mem_cons,List.not_mem_nil,or_false,EmbeddingLike.apply_eq_iff_eq]
  rintro (d|d|d|d|d)
  · exact h p d.symm
  · exact h q d.symm
  · exact h r d.symm
  · exact h s d.symm
  exact h t d.symm

theorem actual_hub (k : Fixed.Wheel A x y) :
    Pass (actual A x y) (hub 2) ↔ Boundary.Colorable A.edge := by
  constructor
  · rintro ⟨_,⟨f,h,rfl⟩,w⟩
    exact exit_at k h (vacancy_iff.mp ((hub_iff _ _).mp w).2.2)
  rintro ⟨f,h⟩
  have g : Fixed.Good A x f := fun _ _ e => h _ _ e.1
  exact ⟨_,(visible k g).1,(hub_iff _ _).mpr
    ⟨rfl,(visible k g).2,vacancy_iff.mpr ⟨f x,fun i => (h _ _ (k.spoke i)).symm⟩⟩⟩

lemma view_turn (y : Seat → V) (f : V → Hue) :
    turn (display (Fixed.pos y t) f) = display y f := rfl

end Frontier

end Xinghan.Plane
