import ThirteenCoreHub

/-! 同一条边至多有两个在表中露面的公共邻点。允许两边本身都未列入表。 -/

namespace Xinghan.Joint.Core

open Xinghan.Joint.Stream Pulse Shore Surgery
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

def corner (G : Graph V) (fs : List (Face V)) (x y a : V) :=
  G.edge x a ∧ G.edge y a ∧ Seen fs a

theorem neq_ends (m : corner G fs x y a) : a ≠ x ∧ a ≠ y :=
  ⟨fun e => G.irr _ (e ▸ m.1),fun e => G.irr _ (e ▸ m.2.1)⟩

theorem two_corners (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (xy : (cut G v).edge x y) (p : corner (cut G v) fs x y a)
    (r : corner (cut G v) fs x y b) (s : corner (cut G v) fs x y c)
    (ab : a ≠ b) : c = a ∨ c = b := by
  apply Classical.byContradiction
  intro h
  obtain ⟨ca,cb⟩ := not_or.mp h
  obtain ⟨ax,ay⟩ := neq_ends p
  obtain ⟨bx,by₀⟩ := neq_ends r
  obtain ⟨cx,cy⟩ := neq_ends s
  exact three_paths_forbidden w.planar xy.1 p.1.1 r.1.1 s.1.1 p.2.1.1 r.2.1.1 s.2.1.1
    ab (Ne.symm ca) (Ne.symm cb)
    (around_pair w q xy s.1 s.2.1 p.2.2 r.2.2 ⟨ax,ay,Ne.symm ca⟩ ⟨bx,by₀,Ne.symm cb⟩)
    (around_pair w q xy p.1 p.2.1 r.2.2 s.2.2 ⟨bx,by₀,ab.symm⟩ ⟨cx,cy,ca⟩)
    (around_pair w q xy r.1 r.2.1 p.2.2 s.2.2 ⟨ax,ay,ab⟩ ⟨cx,cy,cb⟩)

theorem corner.of_face (q : Surface G.edge Y fs) (h : CyclicFace fs a x y) :
    corner G fs x y a :=
  ⟨G.symm (read_cyclic q h).1,(read_cyclic q h).2.2,x,y,h⟩

theorem corner.flip (m : corner G fs x y a) : corner G fs y x a :=
  ⟨m.2.1,m.1,m.2.2⟩
end Xinghan.Joint.Core
