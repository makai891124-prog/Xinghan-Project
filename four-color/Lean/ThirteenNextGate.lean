import ThirteenGateFive

/-!
# 非零内项要么有入口，要么有指定的五步出口

只在第七、第八层的异侧第三点作一次单翻。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Two)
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

def Setup.nextExit (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  ∃ u j z y, P.innerStep fs σ i z y ∧ P.coilLevel σ y = 7 ∧ P.coilLevel σ z = 8 ∧
    (cut G v).edge u y ∧ (cut G v).edge u z ∧
    mask c u ≠ (f B).1 ∧ tag (cut G v).edge (lanePin x l) c u = some j ∧
    P.start σ u = f D ∧ ¬ P.alignedAt σ u ∧ dimAt (stamp (P.history σ u)) ∧
    ¬ Fixed.Stuck5 G v x f (P.start (toggleAt j σ))

theorem Setup.local_port (P : Setup G v x l f c)
    (hs : P.live σ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (fill : TriangleSpan (cut G v).edge)
    (go : P.out σ i ≠ σ i) (nz : P.innerSum fs σ i true ≠ 0) :
    P.hasPort fs σ i ∨ P.nextExit fs σ i := by
  obtain ⟨a,es,loop,_,pos,_⟩ := P.nonzero_coil hs surface go nz
  obtain ⟨z,hz,⟨y,_,zy,hy⟩,w,_,zw,hw⟩ :=
    P.through_level hs surface go loop (by omega) 8 (by decide) (by decide)
  obtain ⟨bz,_,_,path,_⟩ := P.start_arms hs surface go zy zw (.inr hz) (.inr hy) (.inr hw)
  obtain ⟨_,z5,_,_⟩ := P.split_seven_nine hs surface go zy zw hy hz hw
  obtain ⟨u,off,out,uz,_,yu⟩ := P.inner_triangle surface zy
  have uy := (cut G v).symm yu
  obtain ⟨mu,mz⟩ := P.finite.2 _ _ uz
  have ad : mask c u ≠ (f B).1 := fun h => out (P.owners_along zy.1 ((cut G v).symm uz) h)
  have zB := P.chart.separate ((P.five_color_at hs mz).trans z5)
  by_cases hu : dimAt (stamp (P.history σ u))
  · have zH : dimAt (stamp (P.history σ z)) := .inr ((P.open_time hs mz 4 (by decide)).1.mp zB)
    have d := (P.ad_two ad σ).resolve_left (fun old =>
      P.cross_mask_clash hs uz ad old bz (path.step (.inr uy) (.inl old)) hu zH)
    cases tu : tag (cut G v).edge (lanePin x l) c u with
    | none =>
      apply Or.inl
      apply P.pinned_contact hs surface links ad off tu d uy zy.2.1 path
      apply fill.exact
      · intro a b
        unfold Setup.gateCross
        omega
      · exact fun _ _ _ => P.gateCross_closed ad i
    | some j =>
      by_cases ht : Fixed.Stuck5 G v x f (P.start (toggleAt j σ))
      · exact .inl (P.free_contact hs ht surface links ad off uy uz zy.2.1 zy.1 path bz hu zH tu
          (P.throat_exact fill ad tu i))
      exact .inr ⟨u,j,z,y,zy,hy,hz,uy,uz,ad,tu,d,off,hu,ht⟩
  obtain ⟨d,_,on',_,dz,yd,_⟩ := P.reset_coil hs surface zy
  have key : selected (P.coilLevel σ z) (P.coilLevel σ y) := .inr ⟨hz,.inl hy⟩
  have pair := (P.record_key hs surface go zy key dz yd).1 on'
  have hit := ((P.record_key hs surface go zy key uz yu).2 pair).mpr off
  obtain ⟨b,gate,ok⟩ := P.low_port hs surface links go ad off uy uz zy.2.1 zy.1 path hit zB hu
  exact .inl ⟨u,b,gate,ok⟩

end Xinghan.Joint
