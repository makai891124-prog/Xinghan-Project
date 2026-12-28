import FourteenTripleFieldTriple

/-! 五个位置各能取到真实的单零场。三份记录的选择可先于寻找共同内点。 -/

namespace Xinghan.Joint.TripleField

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
open Xinghan.Joint.RimSignal
variable {A B C : V → V → V → Prop}
open Xinghan.Joint.Clusters

def located (Y : Seat → V) (fs : List (Face V)) (o : Seat) (σ : V → V → V → Int) :=
  balanced Y fs σ ∧ ∀ j, rim Y fs σ j = 0 ↔ j = o

theorem located_at (m : Completion.scene G s v Y fs)
    (p : Panel G v (pos Y o) l Completion.tones g) :
    located Y fs (next o) (report (observed g)) := by
  have t : Shadow.Chart (g ∘ Y) o Completion.tones := by
    refine ⟨p.chart.separate,?_⟩
    intro j
    have e := p.chart.read j
    rw [Shadow.at_p] at e
    exact e
  refine ⟨from_color m p.proper,?_⟩
  intro j
  rw [zero m p.proper (read_report (colors_local m.shortest.1.1 p.proper))]
  have e := t.unique (back j)
  unfold Shadow.Merge at e
  simp only [Function.comp_apply,next_back] at e
  rw [e]
  constructor
  · intro h
    rw [← h,next_back]
  rintro rfl
  exact back_next _

theorem each (m : Completion.scene G s v Y fs) (i : Seat) :
    ∃ σ, located Y fs i σ := by
  obtain ⟨g,h⟩ := (m.views (back i)).first
  have r := located_at m h
  rw [next_back] at r
  exact ⟨_,r⟩

theorem located.diff (a : located Y fs i₁ σ) (b : located Y fs i₂ τ)
    (d : i₁ ≠ i₂) : differs Y fs σ τ :=
  ⟨i₁,fun q => d ((b.2 _).mp (q.mp ((a.2 _).mpr rfl)))⟩

theorem any_three (m : Completion.scene G s v Y fs) (bad : ¬DoubleUse G v)
    (a : located Y fs i₁ σ) (b : located Y fs i₂ τ) (c : located Y fs i₃ ρ)
    (p : i₁ ≠ i₂) (q : i₁ ≠ i₃) (r : i₂ ≠ i₃) :
    ∃ x, internal Y x ∧ charge fs (product σ τ ρ) x ≠ 0 :=
  interior_contact m bad a.1 b.1 c.1 (a.diff b p) (a.diff c q) (b.diff c r)

end Xinghan.Joint.TripleField
