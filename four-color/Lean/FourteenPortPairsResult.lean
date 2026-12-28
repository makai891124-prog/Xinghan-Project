import FourteenPortPairsCore

/-! 已知第三与第五条圈边各付一单位。在无出口假设下，最小区域不能碰第四边，前两条也至多碰一条。 -/

namespace Xinghan.Joint.PortPairs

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
open Xinghan.Joint.StripFlow (sheet)
open Xinghan.Joint.OddFlow (insideList)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.Relative (one)
open Xinghan.Joint.Repaint (first second)
open Xinghan.Joint.OneSeat (single)
variable {g : V → Color} {μ h : V → Bool} {p : V → Int}
  {α β γ δ : Int} {i₁ i₂ : Seat}
open Xinghan.Joint.SquareStep (small double narrow feeds)
variable {A B : V → V → Prop} {F : (V → V → Prop) → Prop}
  {b₁ b₂ : (V → V → Prop) → Int}
open Xinghan.Joint.UnitCuts
variable {Q : Face V → Int} {f : Face V} {P : V → V → Int}
open Xinghan.Joint.FaceCuts
open Xinghan.Joint.PortField (inlet admissible)
variable {i₃ i₄ o : Seat}

theorem no_middle (m : sheet G v Y fs) (d : insideList Y fs D)
    (h : normal fs Q) (a : pays Y fs D Q .r .t) (bad : ¬Colorable G.edge) :
    ¬active Y fs D Q .s := by
  intro b
  have u : ¬pays Y fs D Q .r .s := fun w => bad (edge_exit m d h (i₁ := .r) w)
  have v : ¬pays Y fs D Q .s .t := fun w => bad (edge_exit m d h (i₁ := .s) w)
  exact trans (limited a) (present a) b (present (symm a)) u v a

theorem no_both (m : sheet G v Y fs) (d : insideList Y fs D)
    (h : normal fs Q) (a : pays Y fs D Q .r .t) (bad : ¬Colorable G.edge) :
    active Y fs D Q .p → ¬active Y fs D Q .q := by
  intro p q
  have e : ¬pays Y fs D Q .t .p := fun w => bad (edge_exit m d h (i₁ := .t) w)
  have f : ¬pays Y fs D Q .p .q := fun w => bad (edge_exit m d h (i₁ := .p) w)
  have g : ¬pays Y fs D Q .q .r := fun w => bad (edge_exit m d h (i₁ := .q) w)
  have u := trans (limited a) (present (symm a)) p q e f
  exact trans (limited a) (present (symm a)) q (present a) u g (symm a)

theorem support (m : sheet G v Y fs) (d : insideList Y fs D)
    (h : normal fs Q) (a : pays Y fs D Q .r .t) (bad : ¬Colorable G.edge)
    (c : core fs D Q A) :
    holds Y A .r ∧ holds Y A .t ∧ ¬holds Y A .s ∧ (¬holds Y A .p ∨ ¬holds Y A .q) := by
  simp only [trace d c]
  exact ⟨present a,present (symm a),no_middle m d h a bad,by
    by_cases p : active Y fs D Q .p
    · exact .inr (no_both m d h a bad p)
    exact .inl p⟩

theorem chain_exit (m : sheet G v Y fs) (d : insideList Y fs D)
    (h : normal fs Q) (a : pays Y fs D Q .r .t)
    (p : active Y fs D Q .s ∨ (active Y fs D Q .p ∧ active Y fs D Q .q)) : Colorable G.edge := by
  apply Classical.byContradiction
  intro bad
  exact p.elim (no_middle m d h a bad) (fun ⟨x,y⟩ => no_both m d h a bad x y)

end Xinghan.Joint.PortPairs
