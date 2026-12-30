import FourSites

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Shadow (Seat Ink)
open Shadow.Seat
variable {S : Finset V} {x : V}
open Shadow (Word atSeat)
variable {w : Word} {A : Reduction.Graph V} {y : Seat → V} {f : V → Boundary.Color}

open Fin.CommRing
variable {E J : Finset (V × V)} {i a b c d : V}

variable [Fintype V]

def atDiagonal (A : Reduction.Graph V) (x : V) (y : Seat → V) : ℤ :=
  testSum (allEdges (Reduction.cut A x).edge) {(y p,y r)}
    (fourSites (y p) (y q) (y s) (y t))

lemma steady_mem :
    unlike (allEdges (Reduction.cut A x).edge) f ↔ Fixed.Good A x f := by
  constructor
  · exact fun h j l e => h (j,l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  · exact fun h _ e => h _ _ (Finset.mem_filter.mp e).2

omit [Fintype V] in
lemma join_twin : joined {(a,b)} f ↔ f a = f b := by
  simp [joined]

lemma diagonal_zero :
    atDiagonal A x y = 0 ↔ ∀ f : V → Hue,
      Fixed.Good A x f → f (y p) = f (y r) →
        fourSites (y p) (y q) (y s) (y t) (readFirst f) = 0 ∧
        fourSites (y p) (y q) (y s) (y t) (secondColumn f) = 0 := by
  rw [atDiagonal,zero_test_iff (sites_linear _ _ _ _)]
  constructor
  · intro h f m u
    have l := steady_mem.mpr m
    have k := join_twin.mpr u
    obtain ⟨j,w⟩ := rows_swap _ _ l k
    exact ⟨h _ l k,h _ j w⟩
  · intro h f m u
    exact (h f (steady_mem.mp m) (join_twin.mp u)).1

omit [Fintype V] in
lemma diagonal_pins (k : Fixed.Wheel A x y) (m : Fixed.Good A x f)
    (e : f (y p) = f (y r)) :
    fourSites (y p) (y q) (y s) (y t) (readFirst f) = 0 ∧
    fourSites (y p) (y q) (y s) (y t) (secondColumn f) = 0 ↔ ¬ Vacancy (f ∘ y) := by
  have h := wheel_clean k m
  have v : f (y p) ≠ f (y s) := fun u => (h r) (e.symm.trans u)
  have d : f (y p) ≠ f (y t) := (h t).symm
  rw [vacancy_twin h e,not_or]
  constructor
  · exact fun m => column_clash v d m.1 m.2
  · rintro ⟨a,b⟩
    exact ⟨coloured_four (fun u => bitValue u.1) even_first (h p) v d a (Ne.symm b) (h s),
      coloured_four (fun u => bitValue u.2) (by decide) (h p) v d a (Ne.symm b) (h s)⟩

theorem diagonal_positive (k : Fixed.Wheel A x y) :
    0 < atDiagonal A x y ↔ ∃ f, Fixed.Good A x f ∧ f (y p) = f (y r) ∧ Vacancy (f ∘ y) := by
  have n : 0 ≤ atDiagonal A x y := test_nonnegative (sites_linear _ _ _ _) _ _
  rw [lt_iff_le_and_ne,and_iff_right n,ne_comm,Ne,diagonal_zero]
  constructor
  · intro h
    by_contra q
    apply h
    intro f m e
    exact (diagonal_pins k m e).mpr (fun t => q ⟨f,m,e,t⟩)
  · rintro ⟨f,m,e,u⟩ t
    exact (diagonal_pins k m e).mp (t f m e) u

theorem colour_of_diagonal (k : Fixed.Wheel A x y) (h : atDiagonal A x y ≠ 0) :
    Boundary.Colorable A.edge := by
  have n : 0 ≤ atDiagonal A x y := test_nonnegative (sites_linear _ _ _ _) _ _
  obtain ⟨f,m,_,e⟩ := (diagonal_positive k).mp (by omega)
  exact exit_at k m e

end Xinghan.Plane
