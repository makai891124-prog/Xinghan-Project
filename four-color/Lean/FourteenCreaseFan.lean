import FourteenTripleFieldResult

/-! 面共享一条边时，允许从这一面把同一件事传到另一面。先沿扇形邻接传播，再推广到全盘。 -/

namespace Xinghan.Joint.Crease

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
open Xinghan.Joint.SignField
open Xinghan.Boundary (Pattern Renaming)
variable {g' : V → Color} {P : V → V → V → Prop}

def side (fs : List (Face V)) (x y z : V) :=
  CyclicFace fs x y z ∨ CyclicFace fs y x z

theorem side.swap (t : side fs x y z) : side fs y x z := Or.symm t
theorem side.roll (t : side fs x y z) : side fs y z x :=
  t.elim (fun f => .inl (rotate f)) (fun f => .inr (rotate (rotate f)))

theorem side.edge (m : Completion.scene G s v Y fs) (t : side fs x y z) :
    (cut G v).edge x y := by
  rcases t with t|t
  · exact (tri_edges m.shortest.1.1 t).1
  exact (cut G v).symm (tri_edges m.shortest.1.1 t).1

structure spreads (fs : List (Face V)) (P : V → V → V → Prop) : Prop where
  swap : ∀ x y z, side fs x y z → P x y z → P y x z
  roll : ∀ x y z, side fs x y z → P x y z → P y z x
  cross : ∀ x y z w, side fs x y z → side fs x y w → P x y z → P x y w

def lit (fs : List (Face V)) (P : V → V → V → Prop) (x y : V) :=
  ∃ z, side fs x y z ∧ P x y z

theorem lit.symm (s : spreads fs P) (h : lit fs P x y) : lit fs P y x := by
  obtain ⟨z,e,t⟩ := h
  exact ⟨z,e.swap,s.swap _ _ _ e t⟩

theorem lit.around (s : spreads fs P) (h : lit fs P x y) (f : side fs x y z) :
    lit fs P x z := by
  obtain ⟨i,e,t⟩ := h
  have r := s.cross _ _ _ _ e f t
  exact ⟨y,f.swap.roll,s.roll _ _ _ f.swap (s.swap _ _ _ f r)⟩

theorem fan (m : Completion.scene G s v Y fs) (p : spreads fs P)
    (h : lit fs P x y) (e : (cut G v).edge x z) : lit fs P x z := by
  apply Classical.byContradiction
  intro no
  have a : (cut G v).edge x y := by obtain ⟨_,t,_⟩ := h; exact t.edge m
  obtain ⟨a,b,c,d,f⟩ := m.links x (lit fs P x) ⟨y,a,h⟩ ⟨z,e,no⟩
  apply d
  apply c.around p
  exact f.elim (fun u => .inr u) (fun u => .inl (rotate (rotate u)))

end Xinghan.Joint.Crease
