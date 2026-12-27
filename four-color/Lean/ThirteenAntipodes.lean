import ThirteenNetSite

/-! 按净量符号选择真实出现。 -/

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

theorem signed_item (W : V → V → V → Int) (L : List (Face V)) (n : Int)
    (nz : n ≠ 0) (bal : n = -5 * tipSum W L) :
    ∃ y a b, (y,a,b) ∈ L ∧
      ((0 < n ∧ W y a b < 0) ∨ (n < 0 ∧ 0 < W y a b)) := by
  apply byContradiction
  intro no
  have k (R : List (Face V)) (sub : R ⊆ L) :
      (0 < n → 0 ≤ tipSum W R) ∧ (n < 0 → tipSum W R ≤ 0) := by
    induction R with
    | nil => simp [tipSum]
    | cons e R ih =>
      obtain ⟨y,a,b⟩ := e
      have d : ¬ ((0 < n ∧ W y a b < 0) ∨ (n < 0 ∧ 0 < W y a b)) :=
        fun m => no ⟨y,a,b,sub List.mem_cons_self,m⟩
      have t := ih (fun _ z => sub (List.mem_cons_of_mem _ z))
      simp only [tipSum,List.map_cons,List.sum_cons] at t ⊢
      omega
  have := k _ (fun _ x => x)
  omega

theorem Setup.net_site (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) :
    ∃ y a b, P.netSite fs σ τ i y a b ∧
      ((0 < P.net fs σ i ∧ P.slotRead σ τ false y a b = -4) ∨
        (P.net fs σ i < 0 ∧ P.slotRead σ τ false y a b = 4)) := by
  have eq := (P.cross_total hs ht surface go go' same same' diff).2.2
  obtain ⟨y,a,b,m,w⟩ := signed_item (P.shareAt σ τ false) (fs.flatMap (P.tips i)) _ nz eq
  have site : P.netSite fs σ τ i y a b := ⟨m,by omega⟩
  have t := P.site_info hs ht surface go go' same same' diff site
  exact ⟨y,a,b,site,by omega⟩

theorem Setup.antipodes (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nt : P.net fs τ i ≠ 0) :
    ∃ y a b z d e, P.netSite fs τ σ i y a b ∧ P.netSite fs σ τ i z d e ∧
      P.owner y = some i ∧ P.owner z = some i ∧
      P.bandAt σ τ y = 0 ∧ P.bandAt σ τ z = 5 ∧
      peakAt (stamp (P.history σ y)) ∧ peakAt (stamp (P.history τ z)) := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out τ i ≠ τ i := fun h => nt (P.net_zero fs h)
  obtain ⟨z,d,e,j,_⟩ := P.net_site hs ht surface go go' same same' diff nz
  obtain ⟨y,a,b,k,_⟩ := P.net_site ht hs surface go' go same' same (Ne.symm diff) nt
  obtain ⟨mz,tz,hz,_⟩ := P.site_info hs ht surface go go' same same' diff j
  obtain ⟨my,ty,hy,_⟩ := P.site_info ht hs surface go' go same' same (Ne.symm diff) k
  have t := P.band_reverse hs ht go go' diff my
  exact ⟨y,a,b,z,d,e,k,j,my,mz,by omega,tz,hy,hz⟩

end Xinghan.Joint
