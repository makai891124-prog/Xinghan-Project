import FourteenIndependentFieldsResult

/-! 每个三角形只要已有一个补全，每条同值边就能沿另外两边传递。跨值边已经连接原图的全部连通分量。 -/

namespace Xinghan.Joint.TriangleMass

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

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open AdjacencySum (presents proper_iff)
open Chambers (tri net)
open IndependentFields (flatOn freedoms completions)
variable {r : V → Bool}


theorem third (h : Proper G.edge (label p q)) (u : tri G x y z) (a : p x = p y) :
    p x ≠ p z := by
  intro b
  have d := h x y u.1
  have e := h x z (G.symm u.2.2)
  have f := h y z u.2.1
  simp only [label,ne_eq,Prod.mk.injEq,← a,← b,true_and] at d e f
  exact f (Gauge.bit_unique d e)

theorem on_edge (j : presents G E)
    (c : flatOn E (fun x y => p x ≠ p y) r) (m : G.edge x y) (h : p x ≠ p y) : r x = r y := by
  rcases (j x y).mpr m with u|u
  · exact c x y u h
  · exact (c y x u (Ne.symm h)).symm

theorem transfer (j : presents G E) (cover : ∀ x y, G.edge x y → ∃ z, tri G x y z)
    (h : proper E p q) (c : flatOn E (fun x y => p x ≠ p y) r) :
    ∀ x y, G.edge x y → r x = r y := by
  intro x y m
  by_cases a : p x = p y
  · obtain ⟨z,u⟩ := cover x y m
    have d := third ((proper_iff j).mp h) u a
    exact (on_edge j c (G.symm u.2.2) d).trans (on_edge j c u.2.1 (a ▸ d)).symm
  · exact on_edge j c m a

theorem factor (j : presents G E) (cover : ∀ x y, G.edge x y → ∃ z, tri G x y z)
    (h : proper E p q) (s : List V) :
    freedoms s E (fun x y => p x ≠ p y) = freedoms s E (fun _ _ => True) := by
  apply SignedSum.change
  intro r _
  have w : flatOn E (fun x y => p x ≠ p y) r ↔ flatOn E (fun _ _ => True) r :=
    ⟨fun c x y m _ => transfer j cover h c x y ((j x y).mp (.inl m)),fun c x y m _ => c x y m trivial⟩
  rw [w]

end Xinghan.Joint.TriangleMass
