import SharedHex
import SharedJoint

/-!
# 对角线的见证可以留在原分量的闭邻域

只在接触指定分量的三角面使用二值连通性。这些三角面的三个顶点
都在闭邻域内，因此不需要借助远处的边来连接两个对角点。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (Face)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {fs : List (Face V)}
  {i : K G v x l c} {a b d e : V}

def Setup.nearby (_P : Setup G v x l f c) (i : K G v x l c) (z : V) :=
  i.val z ∨ ∃ u, i.val u ∧ (cut G v).edge u z

def Setup.localEdge (P : Setup G v x l f c) (i : K G v x l c) (u z : V) :=
  (cut G v).edge u z ∧ P.nearby i u ∧ P.nearby i z

theorem Setup.near_face (P : Setup G v x l f c) {u z w : V}
    (uz : (cut G v).edge u z) (zw : (cut G v).edge z w) (wu : (cut G v).edge w u)
    (contact : P.owner u = some i ∨ P.owner z = some i ∨ P.owner w = some i) :
    P.nearby i u ∧ P.nearby i z ∧ P.nearby i w := by
  have atVertex {r : V} (h : P.owner r = some i) : i.val r :=
    (tag_mem_iff i r).mp (P.owner_tag h).2
  rcases contact with h|h|h
  · have m := atVertex h
    exact ⟨.inl m,.inr ⟨u,m,uz⟩,.inr ⟨u,m,(cut G v).symm wu⟩⟩
  · have m := atVertex h
    exact ⟨.inr ⟨z,m,(cut G v).symm uz⟩,.inl m,.inr ⟨z,m,zw⟩⟩
  · have m := atVertex h
    exact ⟨.inr ⟨w,m,wu⟩,.inr ⟨w,m,(cut G v).symm zw⟩,.inl m⟩

theorem Setup.hex_local (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e)
    (col : V → Color) (ac : mask col a = mask col d) (be : mask col b = mask col e)
    (ne : mask col a ≠ mask col b) :
    Reach (P.localEdge i) col a d ∨ Reach (P.localEdge i) col b e := by
  let E := P.localEdge i
  let W := fun u z => hexWeight a b (Reach E col u) (Reach E col z)
  have total := P.flat_near surface i W (fun _ _ => hex_skew _ _ _ _) (by
    intro u z w uz zw wu contact
    obtain ⟨mu,mz,mw⟩ := P.near_face uz zw wu contact
    exact hex_flat E col a b u z w ⟨uz,mu,mz⟩ ⟨zw,mz,mw⟩ ⟨wu,mw,mu⟩)
  unfold lineSum at total
  rw [Ten.perm_sum (R.map (fun t => W t.1 t.2))] at total
  apply byContradiction
  intro miss
  have da : ¬ Reach E col d a := fun h => miss (.inl (Reduction.reverse_walk h))
  have eb : ¬ Reach E col e b := fun h => miss (.inr (Reduction.reverse_walk h))
  have ab : ¬ Reach E col a b := fun h => ne (mask_along h)
  have ba : ¬ Reach E col b a := fun h => ne (mask_along h).symm
  have db : ¬ Reach E col d b := fun h => ne (ac.trans (mask_along h))
  have ea : ¬ Reach E col e a := fun h => ne (be.trans (mask_along h)).symm
  simp [W,hexWeight,here,da,eb,ab,ba,db,ea] at total

end Xinghan.Joint
