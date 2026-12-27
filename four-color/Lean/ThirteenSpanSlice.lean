import ThirteenQuietSides
import ThirteenLocalEnd

/-!
# 剩余切片上的整条分离路径

若本切片没有出口，可同时坚持两个方向的奇负荷，且每一个剩下的位都要有六层。
若连相邻 AD 出口也没有，取一条可达区域最大的路径，还能得到十八项界。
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


def Setup.oddSite (P : Setup G v x l f c) (fs : List (Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  P.live σ ∧ ∃ n : Int, P.net fs σ i = 20 * n + 10

theorem Setup.span_slice (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (ρ : Bits G v x l c) :
    (∃ σ, Frozen P.bc ρ σ ∧ P.exitAt σ) ∨
    ∃ M α, M ⊆ P.bc ∧ Frozen P.bc ρ α ∧ M ≠ [] ∧
      (∀ σ, Frozen M α σ → P.live σ ∧ (∃ i ∈ M, P.oddSite fs σ i) ∧
        ∀ i ∈ P.bc, P.oddSite fs σ i → i ∈ M) ∧
      (∀ i ∈ M, P.hasSpan i ∧
        (∀ bit, ∃ σ, Frozen M α σ ∧ σ i = bit ∧ P.oddSite fs σ i) ∧
        (ConnectedLinks (cut G v).edge fs → 16 ≤ (fs.flatMap (P.collarAt i)).length)) := by
  apply or_iff_not_imp_left.mpr
  intro no
  have live {τ} (k : Frozen P.bc ρ τ) : P.live τ :=
    byContradiction fun h => no ⟨τ,k,P.exit_of_dead h⟩
  obtain ⟨M,α,sub,fr,inside,each⟩ := thin_slice P.bc ρ (P.oddSite fs)
  have ext {ξ} (q : Frozen M α ξ) : Frozen P.bc ρ ξ :=
    fun j n => ((q.subset sub) j n).trans (fr j n)
  have has {ξ} (k : Frozen M α ξ) : ∃ i ∈ M, P.oddSite fs ξ i := by
    have hs := live (ext k)
    obtain ⟨i,m,d⟩ := P.odd_net hs surface
    exact ⟨i,inside ξ k i m ⟨hs,d⟩,hs,d⟩
  obtain ⟨_,m,_⟩ := has (ξ := α) (fun _ _ => rfl)
  refine ⟨M,α,sub,fr,List.ne_nil_of_mem m,
    fun σ k => ⟨live (ext k),has k,inside σ k⟩,?_⟩
  intro i mi
  obtain ⟨σ,s,x,hs,r,h⟩ := each i mi false
  obtain ⟨τ,t,y,ht,n,j⟩ := each i mi true
  have d : σ i ≠ τ i := by simp [x,y]
  have a : P.net fs σ i ≠ 0 := by omega
  have b : P.net fs τ i ≠ 0 := by omega
  refine ⟨P.must_span hs ht surface (ext s) (ext t) d a b,each i mi,?_⟩
  intro links
  have flip {ξ} (k : Frozen M α ξ) : P.live (toggleAt i ξ) :=
    live (ext (fun j no => (ReturnOrder.set_off _ _ (fun e : j = i =>
      no (e.symm ▸ mi))).trans (k j no) : Frozen M α (toggleAt i ξ)))
  exact P.local_sixteen hs (flip s) ht (flip t) surface links (ext s) (ext t) d a b

theorem Setup.long_span_slice (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge)
    (ρ : Bits G v x l c) (none : ¬ P.sliceExit ρ) :
    ∃ M α, M ⊆ P.bc ∧ Frozen P.bc ρ α ∧ M ≠ [] ∧
      (∀ σ, Frozen M α σ → (∃ i ∈ M, P.oddLoad fs σ i) ∧
        ∀ i ∈ P.bc, P.oddSite fs σ i → i ∈ M) ∧
      ∀ i ∈ M, P.hasSpan i ∧ 16 ≤ (fs.flatMap (P.collarAt i)).length ∧
        (∀ bit, ∃ σ, Frozen M α σ ∧ σ i = bit ∧ P.oddLoad fs σ i) ∧
        ((∀ j ∈ M, P.outsideSize j ≤ P.outsideSize i) →
          18 ≤ (fs.flatMap (P.collarAt i)).length) := by
  obtain ⟨M,α,sub,fr,ne,stay,each⟩ := (P.span_slice surface ρ).resolve_left
    (fun ⟨σ,h,e⟩ => none ⟨σ,h,.inl e⟩)
  have odd {ξ j} (q : Frozen M α ξ) (m : j ∈ M) (k : P.oddSite fs ξ j) :
      P.oddLoad fs ξ j := by
    have ext : Frozen P.bc ρ ξ := fun j n => ((q.subset sub) j n).trans (fr j n)
    have h := (P.row_without_nearby (fs := fs) none ext).2 j (sub m)
    obtain ⟨hs,r,e⟩ := k
    exact ⟨⟨hs,h.1,h.2,by omega⟩,r,e⟩
  refine ⟨M,α,sub,fr,ne,?_,?_⟩
  · intro ξ k
    obtain ⟨_,⟨i,m,o⟩,h⟩ := stay ξ k
    exact ⟨⟨i,m,odd k m o⟩,h⟩
  intro i m
  obtain ⟨span,both,len⟩ := each i m
  have each' (bit : Bool) : ∃ σ, Frozen M α σ ∧ σ i = bit ∧ P.oddLoad fs σ i := by
    obtain ⟨σ,s,x,h⟩ := both bit
    exact ⟨σ,s,x,odd s m h⟩
  refine ⟨span,len links,each',?_⟩
  intro peak
  obtain ⟨σ,s,x,q⟩ := each' false
  obtain ⟨τ,t,y,u⟩ := each' true
  exact P.rank_step surface links fill sub peak s t (by simp [x,y]) q.1 u.1

theorem Setup.slice_from_paths (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge) (ρ : Bits G v x l c)
    (short : ∀ i ∈ P.bc, P.hasSpan i → (fs.flatMap (P.collarAt i)).length < 18) :
    P.sliceExit ρ := by
  apply byContradiction
  intro no
  obtain ⟨M,_,sub,_,ne,_,each⟩ := P.long_span_slice surface links fill ρ no
  obtain ⟨i,m,max⟩ := list_peak P.outsideSize M ne
  obtain ⟨span,_,_,up⟩ := each i m
  exact Nat.not_le.mpr (short i (sub m) span) (up max)

end Xinghan.Joint
