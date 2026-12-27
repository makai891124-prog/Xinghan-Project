import TwelveResult
import SharedBalance

/-!
# 无出口时的十步受阻与三角形填充的两个通用引理

本轮的计数证明和逐面抵消证明都从此前的回返定义出发。
两者在本文件之后分开，逐面抵消证明不依赖对边长度界。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Flux (Integrates)
open Xinghan.Ten (Edge)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ : Bits G v x l c} {u h : V}
variable {c' : V → Color}

theorem Setup.all_live_of_bad (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (ξ : Bits G v x l c) : P.live ξ :=
  byContradiction fun h => bad (P.wins (P.exit_of_dead h))

theorem Setup.other_setup (P : Setup G v x l f c) (hs : P.live σ) :
    Setup G v x l f (P.half σ) := by
  obtain ⟨ok,same,_⟩ := P.half_other hs
  obtain ⟨m,n,two⟩ := P.masks
  refine ⟨P.wheel,P.finite,ok,Twin.chart_of_same P.chart same,P.pair,m,n,?_⟩
  intro d good eq
  exact two d good fun u pin => (eq u pin).trans (same u pin)

def TriangleSpan (E : V → V → Prop) : Prop :=
  ∀ a es, Travel E a a es →
    ∃ (ts : List (Ten.Face V)) (m n : List (Edge V)),
    (∀ t ∈ ts, E t.1 t.2.1 ∧ E t.2.1 t.2.2 ∧ E t.2.2 t.1) ∧
    ((ts.flatMap Ten.sides) ++ m ++ m.map Prod.swap).Perm (es ++ n ++ n.map Prod.swap)

theorem TriangleSpan.exact {H : Graph V} {W : V → V → Int}
    (fill : TriangleSpan H.edge) (skew : ∀ a b, W a b = -W b a)
    (closed : ∀ a b d, H.edge a b → H.edge b d → H.edge d a →
      W a b + W b d + W d a = 0) : Integrates H.edge W := by
  apply (potential_iff (fun _ _ => H.symm) skew).mpr
  intro a es walk
  obtain ⟨ts,m,n,ok,eq⟩ := fill a es walk
  let q (e : Edge V) := W e.1 e.2
  have zero := Ten.sum_faces q ts (fun f hf =>
    closed _ _ _ (ok f hf).1 (ok f hf).2.1 (ok f hf).2.2)
  have h := Ten.perm_sum (eq.map q)
  simp only [List.map_append,List.sum_append,
    Ten.sum_opposite q skew m,Ten.sum_opposite q skew n,zero] at h
  change (es.map q).sum = 0
  omega

end Xinghan.Joint
