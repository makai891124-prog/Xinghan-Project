import FourteenSignFieldRim

/-! 把项目中的四色目标精确移到面上。内部平衡已有解，要求再使两相邻外点同时平衡。 -/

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
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
variable {o : Seat}

theorem extra_repeat (w : Fixed.Wheel G v Y) (h : Proper G.edge g)
    (t : g (Y .p) = g (Y .r)) : g (Y .t) = g (Y .q) ∨ g (Y .q) = g (Y .s) := by
  apply Classical.byContradiction
  intro no
  have l : g (Y .p) ≠ g (Y .s) := t ▸ h _ _ (w.ring .r)
  have d : Kempe.Distinct g (Y .p) (Y .q) (Y .s) (Y .t) :=
    ⟨h _ _ (w.ring .p),l,(h _ _ (w.ring .t)).symm,
      fun a => no (.inr a),fun a => no (.inl a.symm),h _ _ (w.ring .s)⟩
  rcases d.covers (g v) with a|a|a|a <;> exact h _ _ (w.spoke _) a

theorem from_full (m : Completion.scene G s v Y fs) (h : Proper G.edge g) :
    gates (rim Y fs (report (observed g))) := by
  have t : Proper (cut G v).edge g := fun _ _ e => h _ _ e.1
  have r := read_report (colors_local m.shortest.1.1 t)
  obtain ⟨i,e⟩ := Fixed.has_merge m.wheel t
  have b := extra_repeat (m.wheel.view i) h e
  have z := (zero m t r (next i)).mpr (by rw [back_next]; exact e)
  rcases b with b|b
  · exact ⟨i,(zero m t r i).mpr b,z⟩
  exact ⟨next i,z,(zero m t r _).mpr (by rw [back_next]; exact b)⟩

def exit (Y : Seat → V) (fs : List (Face V)) :=
  ∃ σ, balanced Y fs σ ∧ gates (rim Y fs σ)

theorem exit_iff (m : Completion.scene G s v Y fs) : exit Y fs ↔ DoubleUse G v := by
  constructor
  · rintro ⟨_,f,t⟩
    exact restore m f t
  intro h
  obtain ⟨g,u⟩ := (double_iff m.wheel.rim rfl).mp h
  exact ⟨_,from_color m (g := g) (fun _ _ a => u _ _ a.1),from_full m u⟩

def two_zeros := ∀ (V : Type) (G : Graph V) (s : List V) (v : V) (Y : Seat → V)
  (fs : List (Face V)), Completion.scene G s v Y fs → exit Y fs

theorem four_iff_sign : FourColor ↔ two_zeros := by
  rw [Completion.four_iff_exit]
  exact ⟨fun h V G s v Y fs m => (exit_iff m).mpr (h V G s v Y fs m),
         fun h V G s v Y fs m => (exit_iff m).mp (h V G s v Y fs m)⟩

end Xinghan.Joint.SignField
