import FourteenCreaseFan

/-! 任取一张有记录的面，在同一张删点图的整个支撑上传播。 -/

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

theorem extend (m : Completion.scene G s v Y fs) (p : spreads fs P)
    (h : lit fs P x y) (u : Walk G.edge (fun i => i ≠ v ∧ i ≠ v) x a) :
    ∃ b, lit fs P a b := by
  induction u with
  | start => exact ⟨_,h⟩
  | @step j k prev t n ih =>
    obtain ⟨b,r⟩ := ih
    have e : (cut G v).edge j k :=
      ⟨t.elim id (fun q => G.symm q),prev.ends.1,n.1⟩
    exact ⟨j,(fan m p r e).symm p⟩

theorem all_faces (m : Completion.scene G s v Y fs) (p : spreads fs P)
    (u : side fs x y z) (r : P x y z) (f : side fs a b c) : P a b c := by
  have e := u.edge m
  have t := f.edge m
  have d := m.robust v v x a (m.supp.2 _ _ e.1).1 (m.supp.2 _ _ t.1).1
    e.2.1 e.2.1 t.2.1 t.2.1
  obtain ⟨i,q⟩ := extend m p (y := y) ⟨z,u,r⟩ d
  obtain ⟨w,h,k⟩ := fan m p q t
  exact p.cross _ _ _ _ h f k

theorem some_face (m : Completion.scene G s v Y fs) :
    ∃ x y z, CyclicFace fs x y z := by
  have t := m.wheel.edge .p
  have h := (m.sites.2 (Y .p)).mp
    ((List.mem_erase_of_ne t.2.1).mpr (m.supp.2 _ _ t.1).1)
  exact ⟨_,h⟩

theorem corner_mem (m : Completion.scene G s v Y fs) (p : side fs x y z) :
    x ∈ s.erase v := by
  have t := p.edge m
  exact (List.mem_erase_of_ne t.2.1).mpr (m.supp.2 _ _ t.1).1

end Xinghan.Joint.Crease
