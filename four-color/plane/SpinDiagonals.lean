import SpinExtra

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

open Shadow (Seat atSeat)
open Shadow.Seat

variable {A : Reduction.Graph V} {y : Seat → V} {x : V} {T : Tables V} {f : V → Hue}

lemma wheel_pent (k : Fixed.Wheel A x y) :
    Pent (Reduction.cut A x).edge (y q) (y r) (y s) (y t) (y p) := by
  refine ⟨wheel_arc k,(crosses_at_wheel (k.view q)).1,?_,
    Kempe.Adj.symm (.inl (k.edge p)),Kempe.Adj.symm (.inl (k.edge t))⟩
  rintro ⟨P,Q,l,n,w⟩
  exact (crosses_at_wheel k).1 ⟨Q,P,Reduction.reverse_walk n,Reduction.reverse_walk l,
    fun j u v => w j v u⟩

def diagonals (y : Seat → V) (c : V → V → ℕ) :=
  addFive (fun j => c (Fixed.pos y j q) (Fixed.pos y j t))

lemma diag_coinc (k : Fixed.Wheel A x y)
    (p' : ∀ f ∈ T, Kempe.Proper (Reduction.cut A x).edge f) :
    diagonals y (coinc T) = T.card + exits y T := by
  have h : (∑ _f ∈ T, (1 : ℕ)) = T.card := by simp
  rw [← h,exits,←Finset.sum_add_distrib]
  simp only [diagonals,addFive,coinc,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f v
  rw [←twin_formula k (show Fixed.Good A x f from fun _ _ t => p' _ v t)]
  have e (a b : V) : tally (f a = f b) = tally (f b = f a) :=
    congrArg tally (propext eq_comm)
  rw [e (Fixed.pos y p q),e (Fixed.pos y q q),e (Fixed.pos y r q),e (Fixed.pos y s q),
    e (Fixed.pos y t q)]
  have rep (w : Shadow.Word) : twins w = addFive (fun j => tally (Shadow.Merge w j)) := rfl
  rw [rep]
  simp only [addFive,Shadow.Merge,comp_apply,Fixed.pos,atSeat,Shadow.next]
  omega

variable [Fintype V]

def extraSum (R : V → V → Prop) (T : Tables V) (y : Seat → V) :=
  addFive (fun j => extra R T (Fixed.pos y j q) (Fixed.pos y j p) (Fixed.pos y j t))

theorem diag_extra (k : Fixed.Wheel A x y) (m : Flexible (allEdges (Reduction.cut A x).edge) T)
    (v : ∀ f ∈ T, Kempe.Proper (Reduction.cut A x).edge f) :
    6 * diagonals y (sCount (Reduction.cut A x).edge T) =
    T.card + exits y T + 6 * extraSum (Reduction.cut A x).edge T y := by
  rw [←diag_coinc k v]
  have eq (j : Seat) := extra_eq (wheel_pent (k.view j)) m v
  have l := eq p
  have n := eq q
  have o := eq r
  have g := eq s
  have h := eq t
  simp only [diagonals,extraSum,addFive]
  omega

theorem diag_signed (k : Fixed.Wheel A x y) (m : Flexible (allEdges (Reduction.cut A x).edge) T)
    (v : ∀ f ∈ T, Kempe.Proper (Reduction.cut A x).edge f) :
    T.card + 6 * diagonals y (sCount (Reduction.cut A x).edge T) =
    4 * exits y T + 6 * diagonals y (dCount (Reduction.cut A x).edge T) := by
  have e := diag_coinc k v
  have eq (j : Seat) := pair_identity m (Fixed.pos y j q) (Fixed.pos y j t)
  have l := eq p
  have n := eq q
  have o := eq r
  have g := eq s
  have h := eq t
  simp only [diagonals,addFive] at e ⊢
  omega

end Spin

end Xinghan.Plane
