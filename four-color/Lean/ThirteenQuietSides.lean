import ThirteenMiddlePair

/-!
# 同时选择所有缺少六层分离结构的位

先给定非 BC 初值。得到的安全方向对其他 BC 位的全部改动都有效。
有链的长位仍可以事先任意指定。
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

def Setup.hasSpan (P : Setup G v x l f c) (i : K G v x l c) :=
  (∃ ξ, P.live ξ) ∧ ∃ y z, P.endPair i y z ∧ canTravel (P.withinBC i) y z ∧
    ∀ es, Travel (P.withinBC i) y z es →
      5 ≤ es.length ∧ ∃ u w, (u,w) ∈ es ∧ P.middlePair i y z u w

theorem Setup.must_span (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nt : P.net fs τ i ≠ 0) : P.hasSpan i := by
  obtain ⟨y,_,_,z,_,_,_,_,ends,_,_,path⟩ := P.fixed_ends hs ht surface same same' diff nz nt
  exact ⟨⟨σ,hs⟩,y,z,ends,path,fun _ k =>
    ⟨(P.end_paths hs ends k).1,P.central_edge hs ends k⟩⟩

theorem Setup.no_short_join (P : Setup G v x l f c)
    (short : ∀ y z, P.owner y = some i → P.owner z = some i →
      ∃ es, Travel (P.withinBC i) y z es ∧ es.length < 5) :
    ¬ P.hasSpan i := by
  rintro ⟨_,y,z,m,_,h⟩
  obtain ⟨es,t,lt⟩ := short y z m.1 m.2.1
  exact Nat.not_lt.mpr (h es t).1 lt

theorem Setup.no_middle_join (P : Setup G v x l f c) (hs : P.live σ)
    (miss : ∀ u w, P.withinBC i u w → P.syncH σ u = 1 → P.syncH σ w ≠ 1) :
    ¬ P.hasSpan i := by
  rintro ⟨_,y,z,_,⟨es,t⟩,h⟩
  obtain ⟨_,u,w,_,pair⟩ := h es t
  obtain ⟨_,_,_,_,_,_,_,j,k⟩ := pair.2 σ hs
  exact miss u w pair.1 j k

theorem Setup.quiet_side (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (ρ : Bits G v x l c) (miss : ¬ P.hasSpan i) :
    ∃ bit : Bool, ∀ σ, Frozen P.bc ρ σ → σ i = bit → P.live σ → P.net fs σ i = 0 := by
  by_cases k : ∃ σ, Frozen P.bc ρ σ ∧ P.live σ ∧ P.net fs σ i ≠ 0
  · obtain ⟨σ,s,hs,nz⟩ := k
    refine ⟨!(σ i),fun τ t h ht => byContradiction fun nt =>
      miss (P.must_span hs ht surface s t ?_ nz nt)⟩
    rw [h]
    simp
  exact ⟨false,fun σ s _ h => byContradiction fun nz => k ⟨σ,s,h,nz⟩⟩

noncomputable def Setup.noSpanBits (P : Setup G v x l f c) :=
  P.bc.filter (fun i => decide (¬ P.hasSpan i))

theorem Setup.all_quiet_sides (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (ρ : Bits G v x l c) :
    ∃ σ, Frozen P.noSpanBits ρ σ ∧ ∀ i ∈ P.noSpanBits, ∀ τ, Frozen P.bc ρ τ → τ i = σ i →
      P.live τ → P.net fs τ i = 0 := by
  have bit (i) (m : i ∈ P.noSpanBits) := P.quiet_side surface ρ
    (of_decide_eq_true (List.mem_filter.mp m).2)
  let row := fun i => if h : i ∈ P.noSpanBits then choose (bit i h) else ρ i
  refine ⟨row,fun i m => dite_eq_right m,?_⟩
  intro i m τ fr eq live
  have same : τ i = choose (bit i m) := eq.trans (dite_eq_left m)
  exact choose_spec (bit i m) τ fr same live

theorem Setup.no_span_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (ρ : Bits G v x l c)
    (miss : ∀ i ∈ P.bc, ¬ P.hasSpan i) : ∃ σ, Frozen P.bc ρ σ ∧ P.exitAt σ := by
  obtain ⟨σ,k,q⟩ := P.all_quiet_sides surface ρ
  have fr := k.subset (show P.noSpanBits ⊆ P.bc from fun _ m => (List.mem_filter.mp m).1)
  refine ⟨σ,fr,P.exit_of_dead ?_⟩
  intro h
  obtain ⟨i,m,n,j⟩ := P.odd_net h surface
  have mem : i ∈ P.noSpanBits := List.mem_filter.mpr ⟨m,decide_eq_true (miss i m)⟩
  have z := q i mem σ fr rfl h
  omega

end Xinghan.Joint
