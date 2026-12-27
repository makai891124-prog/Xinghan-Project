import ThirteenRankChoice

/-!
# 总环绕留下的见证

固定任意非 BC 位。在同一切片和它的 AD 单翻邻居均没有相应出口时，
有一个不少于十八项的位在两向上都承担奇数倍双绕数。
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


def Setup.sliceExit (P : Setup G v x l f c) (ρ : Bits G v x l c) :=
  ∃ σ, Frozen P.bc ρ σ ∧ (P.exitAt σ ∨
    ∃ j, j ∉ P.bc ∧ (∀ r ∈ P.bc, toggleAt j σ r = σ r) ∧ P.earlyWitness (toggleAt j σ))

def Setup.oddLoad (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  P.pending fs σ i ∧ ∃ n : Int, P.net fs σ i = 20 * n + 10

theorem Setup.row_without_nearby (P : Setup G v x l f c)
    (none : ¬ P.sliceExit ρ) (fr : Frozen P.bc ρ σ) :
    P.live σ ∧ ∀ i ∈ P.bc, P.live (toggleAt i σ) ∧ ¬ P.nextExit fs σ i := by
  have live {τ} (h : Frozen P.bc ρ τ) : P.live τ :=
    byContradiction fun k => none ⟨τ,h,.inl (P.exit_of_dead k)⟩
  refine ⟨live fr,?_⟩
  intro i m
  have hf : Frozen P.bc ρ (toggleAt i σ) :=
    fun j n => (ReturnOrder.set_off _ _ (fun eq : j = i => n (eq.symm ▸ m))).trans (fr j n)
  refine ⟨live hf,?_⟩
  intro x
  obtain ⟨_,j,k,w,n,z⟩ := P.next_witness x
  exact none ⟨σ,fr,.inr ⟨j,k,w,n,z⟩⟩

theorem Setup.odd_remainder (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge) (ρ : Bits G v x l c) :
    P.sliceExit ρ ∨ ∃ i ∈ P.bc, 18 ≤ (fs.flatMap (P.collarAt i)).length ∧
      ∃ σ τ, Frozen P.bc ρ σ ∧ Frozen P.bc ρ τ ∧ σ i ≠ τ i ∧ P.oddLoad fs σ i ∧
        P.oddLoad fs τ i ∧ ∀ j ∈ P.bc, σ j ≠ τ j → P.outsideSize j ≤ P.outsideSize i := by
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨L,α,sub,fr,stay,each⟩ := thin_slice P.bc ρ (P.oddLoad fs)
  obtain ⟨h,h'⟩ := P.row_without_nearby (fs := fs) no fr
  obtain ⟨k,m,r,n⟩ := P.odd_net h surface
  have z := h' k m
  have e : L ≠ [] := List.ne_nil_of_mem (stay α (fun _ _ => rfl) k m
    ⟨⟨h,z.1,z.2,by omega⟩,r,n⟩)
  obtain ⟨i,mi,peak⟩ := list_peak P.outsideSize L e
  obtain ⟨σ,s,x,q⟩ := each i mi false
  obtain ⟨τ,t,y,u⟩ := each i mi true
  have extend {β} (a : Frozen L α β) : Frozen P.bc ρ β :=
    fun j n => ((a.subset sub) j n).trans (fr j n)
  have d : σ i ≠ τ i := by simp [x,y]
  refine ⟨i,sub mi,P.rank_step surface links fill sub peak s t d q.1 u.1,
    σ,τ,extend s,extend t,d,q,u,?_⟩
  intro j _ ne
  exact peak j (byContradiction fun m => ne ((s j m).trans (t j m).symm))

theorem Setup.odd_below_twentyfour (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (s : P.oddLoad fs σ i) (t : P.oddLoad fs τ i)
    (small : (fs.flatMap (P.collarAt i)).length < 24) :
    (P.net fs σ i).natAbs = 10 ∧ (P.net fs τ i).natAbs = 10 ∧
    ((P.innerSum fs σ i true = 0 ∧ (P.outerSum fs σ i).natAbs = 1 ∧
      (P.outerSum fs τ i).natAbs = 1) ∨
    ((P.innerSum fs σ i true).natAbs = 1 ∧ P.outerSum fs σ i = 0 ∧ P.outerSum fs τ i = 0 ∧
      P.net fs σ i = P.net fs τ i ∧ P.lossSite fs σ τ i ∧ P.lossSite fs τ σ i ∧
      6 ≤ P.rest fs σ τ i)) := by
  obtain ⟨⟨hs,hs',no,nz⟩,r,h⟩ := s
  obtain ⟨⟨ht,_,no',nz'⟩,q,k⟩ := t
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out τ i ≠ τ i := fun h => nz' (P.net_zero fs h)
  have fixed := P.inner_rigid hs ht surface go go' same same'
  have first := P.integer_balance hs surface go true
  have second := P.integer_balance ht surface go' true
  have both := P.shared_cost hs hs' ht surface go go' same same' diff
  refine ⟨by omega,by omega,?_⟩
  by_cases n : P.innerSum fs σ i true = 0
  · exact .inl ⟨n,by omega,by omega⟩
  obtain ⟨left,rest,_⟩ :=
    (P.site_or_exit hs ht surface links fill go go' same same' diff n).resolve_right no
  obtain ⟨right,_⟩ := (P.site_or_exit ht hs surface links fill go' go same' same
    (Ne.symm diff) (by omega)).resolve_right no'
  exact .inr ⟨by omega,by omega,by omega,by omega,left,right,by omega⟩

end Xinghan.Joint
