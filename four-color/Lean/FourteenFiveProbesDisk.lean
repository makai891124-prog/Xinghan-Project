import FourteenPairReadingResult

/-! 把三角网计数公式用在删中心后的同一张图。边界上的边也保留在这张图里。 -/

namespace Xinghan.Joint.FiveProbes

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

open IndependentFields (shift translate)
variable {χ : (V → Bool) → Int} {F : (V → Bool) → Int}

open Probes (character weighted coefficient)
open TriangleMass (tight number)
open Chambers (net)
open AdjacencySum (presents)
variable {B : (V → Bool) → (V → Bool) → Int}

open Chambers (tri)
open Xinghan.Shadow (next atSeat Merge)
open Xinghan.Fixed (Wheel Good pos)
open PairReading (sample together)
variable {o : Seat} {g₁ : V → Color}


theorem triangle (w : Completion.scene G s v Y fs) (t : Crease.side fs x y z) :
    tri (cut G v) x y z := ⟨t.edge w,t.roll.edge w,t.roll.roll.edge w⟩

theorem network (w : Completion.scene G s v Y fs) : net (cut G v) := by
  obtain ⟨a,b,c,u⟩ := Crease.some_face w
  refine ⟨⟨a,b,c,triangle w (.inl u)⟩,?_,?_⟩
  · intro x y e
    obtain ⟨z,f⟩ := Chambers.from_edge w e
    exact ⟨z,triangle w f⟩
  intro P h x y z t k i j l n
  have r : Crease.spreads fs P :=
    ⟨fun _ _ _ f => h.swap _ _ _ (triangle w f),
      fun _ _ _ f => h.roll _ _ _ (triangle w f),
      fun _ _ _ _ f g => h.cross _ _ _ _ (triangle w f) (triangle w g)⟩
  obtain ⟨p,f⟩ := Chambers.from_edge w t.1
  obtain ⟨q,g⟩ := Chambers.from_edge w n.1
  exact h.cross _ _ _ _ (triangle w g) n
    (Crease.all_faces w r f (h.cross _ _ _ _ t (triangle w f) k) g)

theorem active (w : Completion.scene G s v Y fs) : tight (cut G v) (s.erase v) := by
  intro x m
  have n : x ≠ v := fun e => (List.Nodup.not_mem_erase w.supp.1) (e ▸ m)
  obtain ⟨y,e,i,_⟩ := w.large x (List.mem_of_mem_erase m) v v
  exact ⟨y,e,n,i⟩

end Xinghan.Joint.FiveProbes
