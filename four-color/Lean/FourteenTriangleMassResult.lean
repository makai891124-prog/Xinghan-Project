import FourteenTriangleMassConnected

/-! 回到原图的有名四色计数。每个顶点位自由求和，最后只剩一张邻接矩阵的核与边数符号。 -/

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


noncomputable def number (s : List V) (E : List (Edge V)) :=
  acc (switchCube s) (fun p => completions s E p)

theorem per_field (a : Supports G s) (m : net G) (u : tight G s) (j : presents G E)
    (p : V → Bool) :
    4 ^ s.length * slice E p = 2 ^ (E.length + 1) * completions s E p := by
  rw [← IndependentFields.formula (AdjacencySum.contains a j) a.1]
  by_cases k : ∃ q, proper E p q
  · obtain ⟨q,h⟩ := k
    rw [factor j m.cover h,one_bit a m u j,Int.pow_succ]
    ac_rfl
  have zero : completions s E p = 0 := by
    apply SignedSum.zero
    intro q _
    simp [mark,show ¬ proper E p q from fun r => k ⟨q,r⟩]
  simp [zero]

theorem exact_count (a : Supports G s) (m : net G) (u : tight G s) (j : presents G E) :
    4 ^ s.length * Z s E = 2 ^ (E.length + 1) * number s E := by
  rw [group,number,← SignedSum.factor,← SignedSum.factor]
  exact SignedSum.change fun p _ => per_field a m u j p

theorem scene (w : Completion.scene G s v Y fs) (j : presents G E) :
    4 ^ s.length * Z s E = 2 ^ (E.length + 1) * number s E := by
  apply exact_count w.supp (Chambers.network w) _ j
  intro x h
  obtain ⟨y,e,_⟩ := w.large x h v v
  exact ⟨y,e⟩

theorem fraction (w : Completion.scene G s v Y fs) (j : presents G E) :
    4 ^ s.length * Z s E = 2 ^ (E.length + 1) *
      acc (switchCube s) (fun p => acc (switchCube s) fun q =>
        mark (Proper G.edge (label p q))) := by
  rw [scene w j]
  simp only [number,completions,proper_iff j]

end Xinghan.Joint.TriangleMass
