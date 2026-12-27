import ThirteenEndPaths

/-!
# 中央边与端点之间的空间分离

先选走法再选边。同一条边和同一对端点对每一份受阻行都有效。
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


open Xinghan.Ten (Face)

def Setup.middlePair (P : Setup G v x l f c) (i : K G v x l c) (y z u w : V) :=
  P.withinBC i u w ∧ ∀ ξ, P.live ξ →
    Reach (cut G v).edge (P.half ξ) (x r) y ∧
    Reach (cut G v).edge (P.half ξ) (x r) z ∧
    Reach (cut G v).edge (P.half ξ) u w ∧
    mask (P.half ξ) u ≠ (f B).1 ∧ mask (P.half ξ) w ≠ (f B).1 ∧
    ¬ Reach (cut G v).edge (P.half ξ) y u ∧ ¬ Reach (cut G v).edge (P.half ξ) z w ∧
    P.syncH ξ u = 1 ∧ P.syncH ξ w = 1

theorem Setup.middle_hinge (P : Setup G v x l f c) (hs : P.live σ)
    (my : P.owner y = some i) (h : P.heightAt σ y = 2 ∨ P.heightAt σ y = 3) :
    P.syncH σ y = 1 := by
  have m := P.owned_member my
  obtain ⟨miss,low⟩ := P.height_middle σ h
  have no := mt (P.fifth_bc hs m).mpr low
  have k := (P.quiet_four hs m).mpr miss
  unfold quietAt winPulse at k
  apply (P.hinge_iff hs m).mpr
  unfold hinge
  grind only

theorem Setup.central_edge (P : Setup G v x l f c)
    (hs : P.live σ) (ends : P.endPair i y z)
    {es : List (Edge V)} (path : Travel (P.withinBC i) y z es) :
    ∃ u w, (u,w) ∈ es ∧ P.middlePair i y z u w := by
  obtain ⟨_,u,w,m,h,atEdge⟩ := (P.end_paths hs ends path).2 2 (by decide) (by decide)
  refine ⟨u,w,m,h,fun ξ live => ?_⟩
  have t := (ends.2.2 ξ live).1
  have hy := P.height_end (u := y) ξ (by omega)
  have hz := P.height_end (u := z) ξ (by omega)
  have hu : P.heightAt ξ u = 2 ∨ P.heightAt ξ u = 3 := by
    rw [P.height_one_bit hs live h.1]
    split <;> omega
  have hw : P.heightAt ξ w = 2 ∨ P.heightAt ξ w = 3 := by
    rw [P.height_one_bit hs live h.2.1]
    split <;> omega
  obtain ⟨nu,au⟩ := P.height_middle ξ hu
  obtain ⟨nw,aw⟩ := P.height_middle ξ hw
  have same : mask (P.half ξ) u = mask (P.half ξ) w := by
    cases a : mask (P.half ξ) u <;> cases b : mask (P.half ξ) w <;>
      cases d : (f B).1 <;> grind only
  exact ⟨P.hit_four_reach live hy,P.hit_four_reach live hz,
    (here _ _ _).step (.inl ⟨h.2.2,same⟩) trivial,au,aw,
    fun k => nu (P.follow_hit live k hy),fun k => nw (P.follow_hit live k hz),
    P.middle_hinge live h.1 hu,P.middle_hinge live h.2.1 hw⟩

end Xinghan.Joint
