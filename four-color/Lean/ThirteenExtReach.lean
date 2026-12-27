import ThirteenSharedCost
import ThirteenDoors

/-!
# 外部各门共用一个 AD 连通分量

用真分量的穿越数作梯度。无须先指定一个钉在 r 的锚点。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface Integrates)
open Xinghan.Ten (stamp Time Edge)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}


theorem Setup.gate_integrates (P : Setup G v x l f c)
    (fill : TriangleSpan (cut G v).edge) (ad : mask c u ≠ (f B).1)
    (i : K G v x l c) : Integrates (cut G v).edge (P.gateCross i u) := by
  apply fill.exact
  · intro a b
    unfold Setup.gateCross
    omega
  · exact fun _ _ _ => P.gateCross_closed ad i

theorem Setup.ext_reach (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge)
    (ga : P.gateAt fs i a d) (gb : P.gateAt fs i b e)
    (ea : P.ext i a) (eb : P.ext i b) : Reach (cut G v).edge c a b := by
  obtain ⟨ad,_,_,y,my,ya,_⟩ := P.actual_gate surface ga
  obtain ⟨bd,_,_,z,mz,zb,_⟩ := P.actual_gate surface gb
  obtain ⟨φ,eq⟩ := P.gate_integrates fill ad i
  have bank {x y} {Q : V → Prop} (w : Walk (cut G v).edge Q x y)
      (flat : ∀ r t, Q r → Q t → P.gateCross i a r t = 0) : φ x = φ y := by
    induction w with
    | start => rfl
    | @step u z h g k ih =>
      have t := (eq _ _ (Reduction.undirect g)).symm.trans (flat _ _ h.ends k)
      omega
  have outside {b} (t : P.ext i b) : φ (x s) = φ b :=
    bank t (fun _ _ au bu => by simp [Setup.gateCross,unitOf,au,bu])
  have same := (outside ea).symm.trans (outside eb)
  have inside : Walk (cut G v).edge (fun u => P.owner u = some i) y z := by
    have w := P.tag_walk (P.owner_tag my).2 (P.owner_tag mz).2
    apply trace_inside w
    intro k h
    have mc := (mask_along h).symm.trans (P.owner_tag my).1
    have tag' := (tag_eq (lanePin x l) h).symm.trans (P.owner_tag my).2
    simp [Setup.owner,mc,tag']
  have avoid {u} (m : P.owner u = some i) : ¬ Reach (cut G v).edge c a u :=
    fun h => ad ((mask_along h).trans (P.owner_tag m).1)
  have both := bank inside (fun _ _ t h => by simp [Setup.gateCross,unitOf,avoid t,avoid h])
  have E := eq _ _ ya
  have F := eq _ _ zb
  apply byContradiction
  intro no
  simp [Setup.gateCross,unitOf,my,mz,avoid my,avoid mz,here,no] at E F
  omega

theorem Setup.prefix_ext (P : Setup G v x l f c)
    (path : P.sharedPrefix σ i z) : P.ext i z :=
  Walk.append (P.p_ext i) (Fixed.stay_inside path (fun _ h m =>
    h.ends.1 ((tag_mem_iff i _).mp (P.owner_tag m).2)))

theorem Setup.ext_aligned (P : Setup G v x l f c)
    (hs : P.live σ) (surface : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge)
    (ga : P.gateAt fs i a d) (gb : P.gateAt fs i b e)
    (ea : P.ext i a) (eb : P.ext i b) (ha : P.alignedAt σ a) : P.alignedAt σ b :=
  P.ad_sync hs (P.actual_gate surface ga).1 ha (P.ext_reach surface fill ga gb ea eb)

end Xinghan.Joint
