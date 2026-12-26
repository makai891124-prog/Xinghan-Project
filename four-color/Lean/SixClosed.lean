import SixSync

/-!
# 只由两个时刻定义的边权

整个闭邻域在时刻 3 未命中时，时刻 5 同组相邻两点的两个标志相同。
因此每一张接触本分量的三角面都能消去。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

theorem Setup.same_flags (P : Setup G v x l f c) (hs : P.live σ)
    (edge : (cut G v).edge u z) (same : mask (P.half σ) u = mask (P.half σ) z)
    (offU : ¬ runHit G v x f (P.start σ) 3 u)
    (offZ : ¬ runHit G v x f (P.start σ) 3 z) :
    P.syncX σ u = P.syncX σ z ∧ P.syncH σ u = P.syncH σ z := by
  have way : Reach (cut G v).edge (P.half σ) u z :=
    (here _ _ _).step (.inl ⟨edge,same⟩) trivial
  have eq : runHit G v x f (P.start σ) 4 u ↔ runHit G v x f (P.start σ) 4 z :=
    ⟨P.follow_hit hs way,P.follow_hit hs (Reduction.reverse_walk way)⟩
  refine ⟨?_,by simp only [Setup.syncH,same,eq]⟩
  by_cases bc : mask (P.half σ) z = (f B).1
  · have cu := P.pull_two hs (P.finite.2 _ _ edge).1 (same.trans bc) offU
    have cz := P.pull_two hs (P.finite.2 _ _ edge).2 bc offZ
    have link : P.hitTwo σ u ↔ P.hitTwo σ z :=
      ⟨P.adj_hits hs 2 (by decide) edge cz,P.adj_hits hs 2 (by decide) ((cut G v).symm edge) cu⟩
    simp only [Setup.syncX,same,link]
  · simp [Setup.syncX,same,bc]

theorem Setup.sync_closed (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (i : K G v x l c)
    (off : ∀ u, P.nearby i u → ¬ runHit G v x f (P.start σ) 3 u) :
    lineSum (fun u z => P.syncX σ u * P.syncH σ z - P.syncX σ z * P.syncH σ u)
      (fs.flatMap (P.collarAt i)) = 0 := by
  apply P.flat_near surface i _ (fun _ _ => by omega)
  intro a b d ab bd da contact
  obtain ⟨ma,mb,md⟩ := P.near_face ab bd da contact
  have two : mask (P.half σ) a = mask (P.half σ) b ∨
      mask (P.half σ) b = mask (P.half σ) d ∨ mask (P.half σ) d = mask (P.half σ) a := by
    cases mask (P.half σ) a <;> cases mask (P.half σ) b <;> cases mask (P.half σ) d <;> simp
  rcases two with e|e|e
  · obtain ⟨p,q⟩ := P.same_flags hs ab e (off _ ma) (off _ mb)
    rw [p,q]; omega
  · obtain ⟨p,q⟩ := P.same_flags hs bd e (off _ mb) (off _ md)
    rw [p,q]; omega
  · obtain ⟨p,q⟩ := P.same_flags hs da e (off _ md) (off _ ma)
    rw [p,q]; omega

end Xinghan.Joint
