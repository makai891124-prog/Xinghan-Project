import FourteenStripFlowPath

/-! 五圈只有第二和第四条边跨簇。用各自内侧的第三点决定内部路径的准确端点。 -/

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

structure ports (Y : Seat → V) (L M : V → Prop) : Prop where
  off : ¬L (Y .p) ∧ ¬M (Y .p)
  front : M (Y .q)
  left : L (Y .r)
  right : L (Y .s)
  back : M (Y .t)

noncomputable def startAt (fs : List (Face V)) (L M : V → Prop) (Y : Seat → V) :=
  if marked fs L M (Y .q) (Y .r) then Y .r else Y .q

noncomputable def endAt (fs : List (Face V)) (L M : V → Prop) (Y : Seat → V) :=
  if marked fs L M (Y .s) (Y .t) then Y .s else Y .t

theorem ends (m : sheet G v Y fs) :
    startAt fs L M Y ≠ endAt fs L M Y := by
  have h := m.wheel.rim.1
  simp only [List.nodup_cons,List.not_mem_nil,List.mem_cons] at h
  unfold startAt endAt
  grind only

theorem trace (b : banks fs L M) (y : ports Y L M) (p : V → Int) :
    total (border Y) (rimPart L M p) = p (Y .q) - p (Y .t) := by
  obtain ⟨⟨a,c⟩,d,e,h,i⟩ := y
  have k := b.apart _ e
  have u := b.apart _ h
  simp [border,rimPart,cross,total,a,c,d,e,h,i,k,u]
  omega

theorem shift (b : banks fs L M) (y : ports Y L M) (p : V → Int) :
    total (border Y) (amount fs L M p) =
      (p (Y .q) - p (Y .t)) - (p (startAt fs L M Y) - p (endAt fs L M Y)) := by
  have l : ¬ marked fs L M (Y .p) (Y .q) := fun r => r.1.elim
    (fun t => y.off.1 t.1) (fun t => y.off.2 t.1)
  have r : ¬ marked fs L M (Y .t) (Y .p) := fun r => r.1.elim
    (fun t => y.off.2 t.2) (fun t => y.off.1 t.2)
  have k : ¬ marked fs L M (Y .r) (Y .s) := fun r => r.1.elim
    (fun t => b.apart _ y.right t.2) (fun t => b.apart _ y.left t.1)
  simp only [border,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,amount,startAt,endAt]
  grind only

theorem endpoint_diff (m : sheet G v Y fs) (b : banks fs L M) (y : ports Y L M)
    (u : (fs.flatMap sides).Perm (border Y ++ D ++ D.map Prod.swap)) :
    response fs L M D (startAt fs L M Y) (endAt fs L M Y) := by
  intro p
  have h := flux m b p u
  rw [trace b y,shift b y] at h
  omega

theorem through (m : sheet G v Y fs) (b : banks fs L M) (y : ports Y L M) :
    path (arc fs L M) (startAt fs L M Y) (endAt fs L M Y) := by
  obtain ⟨_,u⟩ := m.shortest.1.2
  exact along m b u (endpoint_diff m b y u)

end Xinghan.Joint.StripFlow
