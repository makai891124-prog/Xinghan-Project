import SpinDiagonals

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

open Shadow (Seat atSeat)
open Shadow.Seat

variable {A : Reduction.Graph V} {y : Seat → V} {x : V} {T : Tables V} {f : V → Hue}


variable [Fintype V]

def together (A : Reduction.Graph V) (x : V) (y : Seat → V) (T : Tables V) :=
  diagonals y (sCount (Reduction.cut A x).edge T)

def opposed (A : Reduction.Graph V) (x : V) (y : Seat → V) (T : Tables V) :=
  diagonals y (dCount (Reduction.cut A x).edge T)

omit [Fintype V] in
lemma no_vacancy_of_zero (e : exits y T = 0) (h : f ∈ T) : ¬ Vacancy (f ∘ y) := by
  intro q
  have i : openBit (f ∘ y) ≤ exits y T :=
    Finset.single_le_sum (f:=fun g => openBit (g ∘ y)) (fun _ _ => Nat.zero_le _) h
  rw [openBit,ite_eq_left q,e] at i
  omega

omit [Fintype V] in
lemma all_five (h : ¬ Vacancy (f ∘ y)) :
    usesAll (y q) (y r) (y s) (y t) (y p) f := by
  intro u
  by_contra n
  apply h
  refine ⟨u,?_⟩
  intro j e
  cases j <;> simp only [comp_apply] at e <;> tauto

lemma every_cut (k : Fixed.Wheel A x y) (m : Flexible (allEdges (Reduction.cut A x).edge) T)
    (v : ∀ f ∈ T, Kempe.Proper (Reduction.cut A x).edge f) (e : exits y T = 0)
    (j : Seat) : balanced (Reduction.cut A x).edge T (Fixed.pos y j q) (Fixed.pos y j t) := by
  apply sealed_ratio (wheel_pent (k.view j)) m v
  intro f h
  apply all_five
  exact fun g => no_vacancy_of_zero e h ((vacancy_view _ j).mp g)

theorem wheel_ratio (k : Fixed.Wheel A x y) (m : Flexible (allEdges (Reduction.cut A x).edge) T)
    (v : ∀ f ∈ T, Kempe.Proper (Reduction.cut A x).edge f) :
    2 * together A x y T ≥ opposed A x y T ∧
    (opposed A x y T < 2 * together A x y T ↔ 0 < exits y T) := by
  have l := diag_signed k m v
  have h := diag_extra k m v
  unfold together opposed
  refine ⟨by omega,?_,by omega⟩
  intro g
  by_contra v0
  have ct := every_cut k m v (Nat.eq_zero_of_not_pos v0)
  have cu := (ct p).2
  have cv := (ct q).2
  have cw := (ct r).2
  have cx := (ct s).2
  have cy := (ct t).2
  simp only [diagonals,addFive] at g
  omega

theorem quarter_by_paths (k : Fixed.Wheel A x y)
    (m : Flexible (allEdges (Reduction.cut A x).edge) T)
    (v : ∀ f ∈ T, Kempe.Proper (Reduction.cut A x).edge f) :
    T.card ≤ 4 * exits y T ↔ opposed A x y T ≤ together A x y T := by
  have l := diag_signed k m v
  unfold together opposed
  omega

end Spin

end Xinghan.Plane
