import ThirteenOneHeight

/-!
# 两个固定的内点，适用于同一块中的所有受阻行

对见证之间的任意走法给出五次净穿越。中间必有一条边在半程属于
另一个 AD 区。它的两端都是半程根区以外的实际顶点。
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

theorem Setup.height_step (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    {ξ : Bits G v x l c} (live : P.live ξ) (ab : P.withinBC i a b) :
    (P.heightAt ξ a - P.heightAt ξ b).natAbs ≤ 1 := by
  have h := P.band_step hs ht go go' diff ab.1 ab.2.1 ab.2.2
  rw [P.band_is_height hs ht go go' diff ab.1,P.band_is_height hs ht go go' diff ab.2.1] at h
  rw [P.height_one_bit hs live ab.1,P.height_one_bit hs live ab.2.1]
  split <;> omega

theorem Setup.height_end (P : Setup G v x l f c) (σ : Bits G v x l c)
    (h : P.heightAt σ u = 0 ∨ P.heightAt σ u = 5) :
    runHit G v x f (P.start σ) 4 u := by
  unfold Setup.heightAt chartHeight at h
  grind only

theorem Setup.height_middle (P : Setup G v x l f c) (σ : Bits G v x l c)
    (h : P.heightAt σ u = 2 ∨ P.heightAt σ u = 3) :
    ¬ runHit G v x f (P.start σ) 4 u ∧ mask (P.half σ) u ≠ (f B).1 := by
  unfold Setup.heightAt chartHeight at h
  grind only

def Setup.endPair (P : Setup G v x l f c) (i : K G v x l c) (y z : V) :=
  P.owner y = some i ∧ P.owner z = some i ∧
  ∀ ξ, P.live ξ →
    ((P.heightAt ξ y = 0 ∧ P.heightAt ξ z = 5) ∨
     (P.heightAt ξ y = 5 ∧ P.heightAt ξ z = 0)) ∧
    ∀ u w, P.withinBC i u w → (P.heightAt ξ u - P.heightAt ξ w).natAbs ≤ 1

theorem Setup.fixed_ends (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nt : P.net fs τ i ≠ 0) :
    ∃ y a b z d e, P.netSite fs τ σ i y a b ∧ P.netSite fs σ τ i z d e ∧
      P.endPair i y z ∧ P.heightAt σ y = 0 ∧ P.heightAt σ z = 5 ∧
      canTravel (P.withinBC i) y z := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out τ i ≠ τ i := fun h => nt (P.net_zero fs h)
  obtain ⟨y,a,b,z,d,e,m,n,my,mz,sy,sz,_⟩ := P.antipodes hs ht surface same same' diff nz nt
  rw [P.band_is_height hs ht go go' diff my] at sy
  rw [P.band_is_height hs ht go go' diff mz] at sz
  refine ⟨y,a,b,z,d,e,m,n,⟨my,mz,fun ξ k => ?_⟩,sy,sz,P.within_travel my mz⟩
  refine ⟨?_,fun _ _ ab => P.height_step hs ht go go' diff k ab⟩
  rw [P.height_one_bit hs k my,P.height_one_bit hs k mz]
  split <;> omega

theorem Setup.end_paths (P : Setup G v x l f c)
    (hs : P.live σ) (endpoints : P.endPair i y z)
    {es : List (Edge V)} (path : Travel (P.withinBC i) y z es) :
    5 ≤ es.length ∧ ∀ k : Int, 0 ≤ k → k < 5 →
      lineSum (levelFlux (P.heightAt σ) k) es = (if P.heightAt σ y = 0 then 1 else -1) ∧
      ∃ u w, (u,w) ∈ es ∧ P.withinBC i u w ∧
        ((P.heightAt σ u = k ∧ P.heightAt σ w = k+1) ∨
          (P.heightAt σ w = k ∧ P.heightAt σ u = k+1)) := by
  obtain ⟨ends,step⟩ := endpoints.2.2 σ hs
  have d := path.distance _ step
  refine ⟨by omega,fun k lo hi => ?_⟩
  rcases ends with ⟨l,r⟩|⟨l,r⟩
  · rw [ite_eq_left l]
    obtain ⟨u,w,m,h,e⟩ := path.crossing_edge _ k step (by omega) (by omega)
    exact ⟨path.crossing_sum _ k step (by omega) (by omega),u,w,m,h,.inl e⟩
  let F u := P.heightAt σ u
  let H u := -F u
  have move (u w) (edge : P.withinBC i u w) : (H u - H w).natAbs ≤ 1 := by
    have := step u w edge
    unfold H F
    omega
  have a : H y ≤ -k-1 := by unfold H F; omega
  have b : -k-1 < H z := by unfold H F; omega
  obtain ⟨u,w,m,e,aa,bb⟩ := path.crossing_edge _ (-k-1) move a b
  unfold H F at aa bb
  refine ⟨?_,u,w,m,e,.inr ⟨by omega,by omega⟩⟩
  have reversed : lineSum (levelFlux F k) es = unitOf (k < F z) - unitOf (k < F y) := by
    apply path.telescopes (ψ := fun u => unitOf (k < F u))
    intro u w h
    have t : (F u - F w).natAbs ≤ 1 := step u w h
    unfold levelFlux unitOf
    split <;> split <;> split <;> split <;> omega
  unfold F at reversed
  rw [reversed,ite_eq_right (by omega)]
  simp [unitOf,show k < P.heightAt σ y by omega,show ¬ k < P.heightAt σ z by omega]

end Xinghan.Joint
