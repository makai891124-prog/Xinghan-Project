import FourteenRimSignalProbe

/-! 四份单零读数满足模三平行四边形等式时，第五个位置把总符号量提升到整数等式。 -/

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

def square (Q R S T : Seat → Int) :=
  ∀ i, (Q i + T i - R i - S i) % 3 = 0

theorem fifth (a b c d : Seat) : ∃ i, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
  apply Classical.byContradiction
  intro no
  let all : List Seat := [.p,.q,.r,.s,.t]
  have nd : all.Nodup := by simp [all]
  have sub : all ⊆ [a,b,c,d] := by
    intro i _
    have m : ¬(i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d) := fun k => no ⟨i,k⟩
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  have t := nd.length_le_of_subset sub
  simp [all] at t

theorem square.scan (l : square Q R S T) (i : Seat) :
    (probe Q i + probe T i - probe R i - probe S i) % 3 = 0 := by
  have a := l i
  have b := l (next i)
  have c := l (back i)
  unfold probe
  omega

theorem square.lift (l : square Q R S T)
    (a : wave Q i₁ k₁) (b : wave R i₂ k₂) (c : wave S i₃ k₃) (d : wave T i₄ k₄) :
    k₁ + k₄ = k₂ + k₃ ∧
      ∀ j, (mark i₁ k₁ j + mark i₄ k₄ j - mark i₂ k₂ j - mark i₃ k₃ j) % 3 = 0 := by
  have p (j : Seat) : (2 * (mark i₁ k₁ j + mark i₄ k₄ j - mark i₂ k₂ j - mark i₃ k₃ j) -
      (k₁ + k₄ - k₂ - k₃)) % 3 = 0 := by
    have := l.scan j
    have w := a.probe_value j
    have x := b.probe_value j
    have y := c.probe_value j
    have z := d.probe_value j
    omega
  obtain ⟨j,e,f,g,h⟩ := fifth i₁ i₂ i₃ i₄
  have r := p j
  simp only [mark,ite_eq_right e.symm,ite_eq_right f.symm,ite_eq_right g.symm,
    ite_eq_right h.symm] at r
  have t : k₁ + k₄ = k₂ + k₃ := by
    have w := a.unit
    have x := b.unit
    have y := c.unit
    have z := d.unit
    unfold signed at w x y z
    omega
  exact ⟨t,fun i => by have := p i; omega⟩

end Xinghan.Joint.RimSignal
