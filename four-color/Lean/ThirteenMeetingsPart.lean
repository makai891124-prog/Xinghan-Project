import ThirteenMeetingsRest

/-! 余段只由无向端点对决定。两圈确实不同就给出两片不相交的区域。 -/

namespace Xinghan.Joint.Meetings

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

theorem part_rest (h : peripheral G s D) (e : meeting D x y) :
    ∃ z, bridge G (restOf D x y) z x y := by
  rcases e with m|m
  · exact forward_rest h m
  obtain ⟨z,k⟩ := forward_rest h m
  have g : restOf D x y = restOf D y x := by
    funext i
    exact propext ⟨fun p => ⟨p.1,p.2.2,p.2.1⟩,fun p => ⟨p.1,p.2.2,p.2.1⟩⟩
  rw [g]
  exact ⟨z,k.root,k.right,k.left⟩

theorem part_off (u : Supports G s) (pl : Planar G) (g : broad G s)
    (h : peripheral G s D) (l : peripheral G s E) (ne : along D ≠ along E)
    (m : meeting D x y) (n : meeting E x y) (t : restOf D x y i) :
    i ∉ nodes E := by
  intro b
  exact (common_ends u pl g h l ne m n t.1 b).elim t.2.1 t.2.2

theorem parted (u : Supports G s) (pl : Planar G) (g : broad G s)
    (h : peripheral G s D) (l : peripheral G s E) (ne : along D ≠ along E)
    (m : meeting D x y) (n : meeting E x y) :
    disjoint (restOf D x y) (restOf E x y) :=
  fun _ t r => part_off u pl g h l ne m n t r.1

end Xinghan.Joint.Meetings
