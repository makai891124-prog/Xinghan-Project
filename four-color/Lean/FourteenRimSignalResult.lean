import FourteenRimSignalLift

/-! 非退化方格的两条对角线都只能连接互为相反的读数。 -/

namespace Xinghan.Joint.RimSignal

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
variable {i₁ i₂ i₃ i₄ : Seat} {k₁ k₂ k₃ k₄ : Int}

def opposite (Q T : Seat → Int) := ∀ j, (Q j + T j) % 3 = 0

theorem wave.same (a : wave Q o k) (b : wave R o k) : Q = R := by
  funext j
  rcases circle o j with rfl|rfl|rfl|rfl|rfl
  · exact a.zero.trans b.zero.symm
  · exact a.one.trans b.one.symm
  · exact a.two.trans b.two.symm
  · exact a.three.trans b.three.symm
  exact a.four.trans b.four.symm

theorem wave.opposite (a : wave Q o k) (b : wave T o (-k)) : opposite Q T := by
  intro j
  rcases circle o j with rfl|rfl|rfl|rfl|rfl
  · rw [a.zero,b.zero]; rfl
  · rw [a.one,b.one]; omega
  · rw [a.two,b.two]; omega
  · rw [a.three,b.three]; omega
  rw [a.four,b.four]; omega

theorem no_match (a : wave Q i₁ k₁) (b : wave R i₂ k₂) (ne : Q ≠ R) :
    mark i₂ k₂ i₁ = 0 ∨ (mark i₂ k₂ i₁ = -k₁ ∧ k₂ = -k₁) := by
  unfold mark
  split
  · rename_i e
    subst i₂
    have u := a.unit
    have v := b.unit
    have d : k₁ ≠ k₂ := by rintro rfl; exact ne (a.same b)
    unfold signed at u v
    omega
  exact .inl rfl

theorem antipodal (l : square Q R S T) (a : narrow Q) (b : narrow R)
    (c : narrow S) (d : narrow T) (u : Q ≠ R) (v : Q ≠ S) :
    opposite Q T ∧ opposite R S := by
  obtain ⟨i₁,k₁,a⟩ := a
  obtain ⟨i₂,k₂,b⟩ := b
  obtain ⟨i₃,k₃,c⟩ := c
  obtain ⟨i₄,k₄,d⟩ := d
  obtain ⟨f,g⟩ := l.lift a b c d
  have x := no_match a b u
  have y := no_match a c v
  have p := g i₁
  rw [show mark i₁ k₁ i₁ = k₁ by simp [mark]] at p
  have z := a.unit
  have t := d.unit
  have r₂ := b.unit
  have r₃ := c.unit
  unfold signed at z t r₂ r₃
  have e : i₄ = i₁ := by
    apply Classical.byContradiction
    intro ne
    rw [show mark i₄ k₄ i₁ = 0 by simp [mark,ne]] at p
    omega
  subst i₄
  rw [show mark i₁ k₄ i₁ = k₄ by simp [mark]] at p
  have w : k₄ = -k₁ := by omega
  subst k₄
  have r := a.opposite d
  refine ⟨r,?_⟩
  intro i
  have := r i
  have := l i
  omega

end Xinghan.Joint.RimSignal
