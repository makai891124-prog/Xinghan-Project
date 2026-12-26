import SharedLimit

/-!
# 两个时刻的未命中指示量和同步边的顶点势

X 读取第五时刻的 BC 侧在时刻 2 有没有被命中。
H 读取第五时刻的 AD 侧在时刻 4 有没有被命中。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (runHit)
open Xinghan.Twin (K)
open Xinghan.Ten (Time Stamp Sparse Pair Avoid stamp height recent winding)
open Xinghan.TenLocal (norm)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color}
  {σ : Bits G v x l c} {i : K G v x l c} {a b : V}

noncomputable def Setup.syncX (P : Setup G v x l f c) (σ : Bits G v x l c) (u : V) : Int :=
  if mask (P.half σ) u = (f B).1 ∧ ¬ P.hitTwo σ u then 1 else 0

noncomputable def Setup.syncH (P : Setup G v x l f c) (σ : Bits G v x l c) (u : V) : Int :=
  if mask (P.half σ) u ≠ (f B).1 ∧ ¬ runHit G v x f (P.start σ) 4 u then 1 else 0

noncomputable def Setup.syncPot (P : Setup G v x l f c) (σ : Bits G v x l c) (u : V) : Int :=
  let U := stamp (P.history σ u)
  if U 0 ∨ recent U 4 then height U else norm (height U - 2) + 2 - 5 * P.syncH σ u

end Xinghan.Joint
