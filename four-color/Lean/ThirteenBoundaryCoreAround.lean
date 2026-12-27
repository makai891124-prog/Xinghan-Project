import ThirteenBoundaryCorePatch

/-! 非圈顶点的一条邻边被占用时，邻点仍可沿其余三角面绕行。 -/

namespace Xinghan.Joint.BoundaryCore

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl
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


theorem around_neighbor (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (patch : Patch fs Y z N)
    (s : N a) (t : N b) (ad : a ≠ d) (bd : b ≠ d) :
    Walk G.edge (fun x => N x ∧ x ≠ d) a b := by
  let L := fun x => N x ∧ x ≠ d
  let K := fun x => Walk G.edge L a x
  have ha : K a := .start ⟨s,ad⟩
  have hd : ¬K d := fun p => p.ends.2 rfl
  have next {x y} (h : K x) (n : ¬K y) (r : registered fs x z y) : y = d :=
    Classical.byContradiction fun e =>
      n (h.step (.inl (travel q.1 r).1) ⟨patch.grow h.ends.1 r,e⟩)
  apply Classical.byContradiction
  intro nb
  obtain ⟨u,j,ku,nj,p⟩ := patch.cross K ⟨a,s,ha⟩ ⟨b,t,nb⟩
  have jd := next ku nj p
  subst j
  obtain ⟨i,l,m,n,r⟩ := patch.cross (fun x => K x ∨ x = d)
    ⟨a,s,.inl ha⟩ ⟨b,t,not_or.mpr ⟨nb,bd⟩⟩
  have ⟨nl,ld⟩ := not_or.mp n
  have e := m.resolve_left (fun g => ld (next g nl r))
  subst i
  have zd := adjacent_table (entry (turn p)) q.1
  have ul : u ≠ l := fun e => nl (e ▸ ku)
  have unique : ∀ i j, K i → ¬K j → flow (linkTable fs z) i j ≠ 0 → i = u ∧ j = d := by
    intro i j k n g
    have m := swap_read.mpr ((read_nonzero w q).mpr g)
    have e := next k n m
    subst j
    have h := two_corners w q zd (registered.at_corner p q.1)
      ((turn r).at_corner q.1) (m.at_corner q.1) ul
    exact ⟨h.resolve_right (fun e => nl (e ▸ k)),rfl⟩
  have val := out_single ku hd unique
  exact (read_nonzero w q).mp (swap_read.mp p) (val.symm.trans (patch.zero q.1 (fun _ h => h.ends.1)))

end Xinghan.Joint.BoundaryCore
