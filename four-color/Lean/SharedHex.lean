import SharedFlat
import SharedRing

/-!
# 四边表的两条对角线

给定任意二值投影，每个三角面都有两个顶点落在同一连通分量。
对两个指定的分量计数，正穿过它们的边记 +1，反方向记 -1。
这样的边权在每个面上和为零，故在一整个分量的对边表上和为零。
四个角的投影交替时，至少一条对角线的两端属于同一分量。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {i : K G v x l c}
  {fs : List (Ten.Face V)} {a b d e : V}

noncomputable def hexWeight (a b : V) (p q : V → Prop) : Int :=
  (if p a ∧ q b then 1 else 0) - (if q a ∧ p b then 1 else 0)

theorem hex_skew (a b : V) (p q : V → Prop) :
    hexWeight a b p q = -hexWeight a b q p := by
  unfold hexWeight
  omega

theorem hex_flat (E : V → V → Prop) (col : V → Color) (a b u z w : V)
    (uz : E u z) (zw : E z w) (wu : E w u) :
    hexWeight a b (Reach E col u) (Reach E col z) +
    hexWeight a b (Reach E col z) (Reach E col w) +
    hexWeight a b (Reach E col w) (Reach E col u) = 0 := by
  have same {r t} (edge : E r t) (h : mask col r = mask col t) :
      Reach E col r = Reach E col t :=
    BitFiber.together ((here E col r).step (.inl ⟨edge,h⟩) trivial)
  have two : mask col u = mask col z ∨ mask col z = mask col w ∨ mask col w = mask col u := by
    cases mask col u <;> cases mask col z <;> cases mask col w <;> simp
  rcases two with h | h | h
  · rw [same uz h]
    unfold hexWeight
    omega
  · rw [same zw h]
    unfold hexWeight
    omega
  · rw [same wu h]
    unfold hexWeight
    omega

theorem Setup.hex_ring (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e)
    (col : V → Color) (ac : mask col a = mask col d) (be : mask col b = mask col e)
    (ne : mask col a ≠ mask col b) :
    Reach (cut G v).edge col a d ∨ Reach (cut G v).edge col b e := by
  let E := (cut G v).edge
  let W := fun u z => hexWeight a b (Reach E col u) (Reach E col z)
  have total := P.flat_collar surface i W
    (fun _ _ => hex_skew _ _ _ _) (hex_flat E col a b)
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
