import FourteenSignFieldRead

/-! 双向翻译保留每个面的符号。倒推时先选局部原点，再同时对齐，最后恢复两位颜色。 -/

namespace Xinghan.Joint.SignField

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

def report (U : V → V → Int) (x y z : V) := if turn U x y z = 1 then (1:Int) else -1

theorem read_report (h : local_frames fs U) : reads fs U (report U) := by
  intro x y z t
  have n := h.nonzero x y z t
  unfold report turn
  unfold turn at n
  split <;> omega

theorem record (f : Surface G.edge Y fs) (h : local_frames fs U) :
    balanced Y fs (report U) := by
  constructor
  · intro x y z _
    unfold report
    split <;> simp
  · intro x y z t
    unfold report
    rw [h.agree _ _ _ t]
  intro x n
  rw [measured (read_report h),inside_sum f n]
  rfl

theorem from_color (m : Completion.scene G s v Y fs) (h : Proper (cut G v).edge g) :
    balanced Y fs (report (observed g)) :=
  record m.shortest.1 (colors_local m.shortest.1.1 h)

theorem to_color (m : Completion.scene G s v Y fs) (h : balanced Y fs σ) :
    ∃ g, Proper (cut G v).edge g ∧ reads fs (observed g) σ := by
  obtain ⟨U,t,r⟩ := frames m h
  obtain ⟨g,u,e⟩ := realize (on_disk m) m.shortest.1.1 t
  exact ⟨g,u,fun a b c f => (e _ _ _ f).trans (r _ _ _ f)⟩

theorem faithful (h : balanced Y fs σ) (f : reads fs U σ) (t : CyclicFace fs x y z) :
    report U x y z = σ x y z := by
  have a := h.sign _ _ _ t
  unfold report
  rw [f _ _ _ t]
  split <;> omega

theorem available (m : Completion.scene G s v Y fs) : ∃ σ, balanced Y fs σ := by
  obtain ⟨a,u⟩ := (m.views .p).first
  exact ⟨_,from_color m u.proper⟩

end Xinghan.Joint.SignField
