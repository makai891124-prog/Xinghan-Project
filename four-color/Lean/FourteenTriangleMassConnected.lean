import FourteenTriangleMassCross

/-! 沿共边三角形传递标价。若表中没有孤立点，整个自由度恰好是一个二值位。 -/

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


def tight (G : Graph V) (s : List V) := ∀ x ∈ s, ∃ y, G.edge x y

theorem connected (m : net G) (u : tight G s)
    (r : V → Bool) (h : ∀ x y, G.edge x y → r x = r y) (i : x ∈ s) (j : y ∈ s) : r x = r y := by
  obtain ⟨b,e⟩ := u x i
  obtain ⟨c,f⟩ := u y j
  obtain ⟨z,t⟩ := m.cover x b e
  obtain ⟨w,n⟩ := m.cover y c f
  have k : Chambers.spread G (fun a _ _ => r x = r a) :=
    ⟨fun a b _ g l => l.trans (h a b g.1),fun a b _ g l => l.trans (h a b g.1),fun _ _ _ _ _ _ l => l⟩
  exact m.linked _ k x b z t rfl y c w n

theorem unique_mark (nd : s.Nodup) (m : p ∈ switchCube s) :
    acc (switchCube s) (fun q => mark (q = p)) = 1 := by
  have h : ∀ q ∈ switchCube s, q ≠ p → mark (q = p) = 0 := by
    intro q _ h
    simp [mark,h]
  rw [acc,Xinghan.SignCube.sum_single (Xinghan.Fixed.cube_nodup nd) m h]
  simp [mark]

theorem one_bit (a : Supports G s) (m : net G) (u : tight G s) (j : presents G E) :
    freedoms s E (fun _ _ => True) = 2 := by
  obtain ⟨x,y,z,t⟩ := m.start
  have i := (a.2 x y t.1).1
  obtain ⟨p,b,h⟩ := cube_matches s (fun _ => false)
  obtain ⟨q,c,k⟩ := cube_matches s (fun _ => true)
  have d : p ≠ q := by
    intro e
    have n := h x i
    rw [e,k x i] at n
    contradiction
  have eq : ∀ r ∈ switchCube s, mark (flatOn E (fun _ _ => True) r) =
      mark (r = p) + mark (r = q) := by
    intro r n
    have iff : flatOn E (fun _ _ => True) r ↔ r = p ∨ r = q := by
      constructor
      · intro g
        have f : ∀ x y, G.edge x y → r x = r y := by
          intro x y e
          rcases (j x y).mpr e with l|l
          · exact g _ _ l trivial
          · exact (g _ _ l trivial).symm
        cases o : r x
        · exact .inl (IndependentFields.known n b fun w l =>
            (connected m u r f l i).trans (o.trans (h w l).symm))
        · exact .inr (IndependentFields.known n c fun w l =>
            (connected m u r f l i).trans (o.trans (k w l).symm))
      · rintro (rfl|rfl) v w e _
        · obtain ⟨l,r⟩ := AdjacencySum.contains a j v w e
          rw [h v l,h w r]
        · obtain ⟨l,r⟩ := AdjacencySum.contains a j v w e
          rw [k v l,k w r]
    rw [iff]
    by_cases o : r = p
    · subst r; simp [mark,d]
    · simp [mark,o]
  unfold freedoms
  rw [SignedSum.change eq,acc,sum_add]
  change acc _ _ + acc _ _ = _
  rw [unique_mark a.1 b,unique_mark a.1 c]
  rfl

end Xinghan.Joint.TriangleMass
