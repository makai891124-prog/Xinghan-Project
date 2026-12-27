import ThirteenInterfaceResult

/-! 部分有向面表的边界仍是闭流。若支撑全落在无旁路的双色层，边界逐边为零。 -/

namespace Xinghan.Joint.Support

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

open Xinghan.Kempe (Color Two)
open Xinghan.BitFiber (mask)

variable {d₁ : V → Color} {k m : Color}

theorem circulation (fs : List (Face V)) (A : V → Prop) :
    out (fs.flatMap sides) A = 0 := by
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    obtain ⟨i,j,k⟩ := t
    unfold out at *
    rw [List.flatMap_cons,total_append,ih]
    simp [sides,total,diff]
    omega

def forest (G : Graph V) (A : V → Prop) :=
  ∀ x y, G.edge x y → A x → A y → ¬Walk (skip G x y).edge A x y

theorem forest.quiet (p : forest G A)
    (h : ∀ i j, flow (fs.flatMap sides) i j ≠ 0 → G.edge i j ∧ A i ∧ A j) :
    ∀ i j, flow (fs.flatMap sides) i j = 0 := by
  intro x y
  apply Classical.byContradiction
  intro n
  obtain ⟨e,u,v⟩ := h _ _ n
  let K := fun i => Walk (skip G x y).edge A x i
  have on : K x := .start u
  have off : ¬K y := p x y e u v
  have b : out (fs.flatMap sides) K = flow (fs.flatMap sides) x y := by
    apply out_single on off
    intro i j f g w
    by_cases l : i = x ∧ j = y
    · exact l
    have r : ¬ (i = y ∧ j = x) := fun t => g (t.2.symm ▸ on)
    obtain ⟨ij,_,j₀⟩ := h _ _ w
    exact (g (f.step (.inl ⟨ij,l,r⟩) j₀)).elim
  exact n (b.symm.trans (circulation _ _))

theorem forest.of_layer (t : noBypass G d₁) (ok : Boundary.Proper G.edge d₁)
    (ne : k.1 ≠ m.1) (classify : ∀ x, A x → Two d₁ k m x) : forest G A := by
  intro x y e u v h
  have q : Walk (skip G x y).edge (Two d₁ k m) x y :=
    Fixed.stay_inside h fun _ p => classify _ p.ends
  have z := ok x y e
  rcases classify _ u with a|a <;> rcases classify _ v with b|b
  · exact z (a.trans b.symm)
  · apply t x y e (by rwa [mask,mask,a,b])
    rwa [a,b]
  · apply t x y e (by rw [mask,mask,a,b]; exact ne.symm)
    rw [a,b]
    exact Fixed.stay_inside q fun _ p => Or.symm p.ends
  exact z (a.trans b.symm)
end Xinghan.Joint.Support
