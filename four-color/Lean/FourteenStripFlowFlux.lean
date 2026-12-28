import FourteenStripFlowPair

/-! 测试函数任取。以每个共用顶点自身的值作权，沿三角面做局部抵消。 -/

namespace Xinghan.Joint.StripFlow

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
open Xinghan.Joint.Area (reversed negative)
open Xinghan.Joint.Directed (path)
variable {L M N : V → Prop} {p q : V → Int}

theorem local_sum (m : sheet G v Y fs) (b : banks fs L M)
    (t : CyclicFace fs x y z) (p : V → Int) :
    amount fs L M p x y + amount fs L M p y z + amount fs L M p z x =
    rimPart L M p x y + rimPart L M p y z + rimPart L M p z x := by
  rw [measure m t,measure m (rotate t),measure m (rotate (rotate t))]
  have i := b.cover _ _ _ t
  have j := b.cover _ _ _ (rotate t)
  have k := b.cover _ _ _ (rotate (rotate t))
  have a := b.apart x
  have d := b.apart y
  have e := b.apart z
  unfold rimPart
  unfold cross at *
  grind only

theorem sum_on (m : sheet G v Y fs) (b : banks fs L M) (p : V → Int)
    (h : ts ⊆ fs) :
    total (ts.flatMap sides) (amount fs L M p) = total (ts.flatMap sides) (rimPart L M p) := by
  induction ts with
  | nil => rfl
  | cons f ts ih =>
    obtain ⟨x,y,z⟩ := f
    have e := local_sum m b (show CyclicFace fs x y z from .inl (h List.mem_cons_self)) p
    rw [List.flatMap_cons,total_append,total_append,ih (fun _ t => h (List.mem_cons_of_mem _ t))]
    simp only [sides,total_cons]
    change _ + (_ + (_ + 0)) + _ = _ + (_ + (_ + 0)) + _
    omega

theorem green (m : sheet G v Y fs) (b : banks fs L M) (p : V → Int) :
    total (fs.flatMap sides) (amount fs L M p) = total (border Y) (rimPart L M p) := by
  rw [sum_on m b p (fun _ t => t),Surgery.side_sum m.shortest.1 (reversePart _ _ _)]

noncomputable def net (fs : List (Face V)) (L M : V → Prop) (p : V → Int) (x y : V) :=
  amount fs L M p x y + amount fs L M p y x

theorem flux (m : sheet G v Y fs) (b : banks fs L M) (p : V → Int)
    (u : (fs.flatMap sides).Perm (border Y ++ D ++ D.map Prod.swap)) :
    total (border Y) (amount fs L M p) + total D (net fs L M p) = total (border Y) (rimPart L M p) := by
  have r := green m b p
  rw [Surgery.perm_total u,total_append,total_append,reversed] at r
  unfold net
  rw [total_add]
  omega

end Xinghan.Joint.StripFlow
