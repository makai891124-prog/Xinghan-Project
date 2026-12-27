import ThirteenFourSigns
import ThirteenFinish

/-!
# 按可达区域的大小选择同一份起点

给每个仍待处理的十四或十六项分量挑方向时，不能擅自改变别的行。
在同一个剩余切片上，若两向都必须保留，则有一个可达区域更大的位也在切片内。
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


theorem list_peak {I : Type} (size : I → Nat) (L : List I) (nonempty : L ≠ []) :
    ∃ i ∈ L, ∀ j ∈ L, size j ≤ size i := by
  induction L with
  | nil => contradiction
  | cons i L ih =>
    by_cases e : L = []
    · subst L
      exact ⟨i,by simp,by simp⟩
    obtain ⟨k,m,h⟩ := ih e
    by_cases a : size k ≤ size i
    · refine ⟨i,List.mem_cons_self,?_⟩
      intro j n
      rcases List.mem_cons.mp n with rfl|n
      · exact Nat.le_refl _
      · exact Nat.le_trans (h j n) a
    refine ⟨k,List.mem_cons_of_mem i m,?_⟩
    intro j n
    rcases List.mem_cons.mp n with rfl|n
    · omega
    · exact h j n

def Setup.pending (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  P.live σ ∧ P.live (toggleAt i σ) ∧ ¬ P.nextExit fs σ i ∧ P.net fs σ i ≠ 0

theorem Setup.pair_climbs (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (s : P.pending fs σ i) (t : P.pending fs τ i)
    (small : (fs.flatMap (P.collarAt i)).length < 18) :
    ∃ j ∈ P.bc, σ j ≠ τ j ∧ P.outsideSize i < P.outsideSize j := by
  obtain ⟨hs,hf,no,n⟩ := s
  obtain ⟨ht,hg,_,m⟩ := t
  obtain ⟨_,_,_,h⟩ := P.sixteen_dichotomy hs hf ht hg surface links fill same same' diff n m small
  rcases h with ⟨_,_,_,_,_,_,up,_⟩|⟨_,_,_,_,inner⟩
  · exact up
  exact (no inner.1).elim

theorem Setup.rank_step (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge)
    {L : List (K G v x l c)} (sub : L ⊆ P.bc)
    (peak : ∀ j ∈ L, P.outsideSize j ≤ P.outsideSize i)
    (same : Frozen L ρ σ) (same' : Frozen L ρ τ) (diff : σ i ≠ τ i)
    (s : P.pending fs σ i) (t : P.pending fs τ i) :
    18 ≤ (fs.flatMap (P.collarAt i)).length := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨j,_,ne,inc⟩ := P.pair_climbs surface links fill (same.subset sub)
    (same'.subset sub) diff s t small
  have member : j ∈ L := byContradiction fun h => ne ((same _ h).trans (same' _ h).symm)
  exact Nat.not_lt.mpr (peak j member) inc

theorem Setup.choose_local (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge)
    (ρ : Bits G v x l c) {L : List (K G v x l c)} (sub : L ⊆ P.bc)
    (small : ∀ i ∈ L, (fs.flatMap (P.collarAt i)).length < 18) :
    ∃ σ, Frozen L ρ σ ∧ ∀ i ∈ L, P.live σ → P.live (toggleAt i σ) →
      P.net fs σ i = 0 ∨ P.nextExit fs σ i := by
  obtain ⟨M,σ,s,fr,inside,each⟩ := thin_slice L ρ (P.pending fs)
  have ss : M ⊆ P.bc := fun _ m => sub (s m)
  have empty : M = [] := by
    apply byContradiction
    intro ne
    obtain ⟨i,m,peak⟩ := list_peak P.outsideSize M ne
    obtain ⟨ξ,h,x,q⟩ := each i m false
    obtain ⟨η,k,y,t⟩ := each i m true
    exact Nat.not_le.mpr (small i (s m))
      (P.rank_step surface links fill ss peak h k (by simp [x,y]) q t)
  refine ⟨σ,fr,?_⟩
  intro i m hs ht
  apply or_iff_not_imp_left.mpr
  intro nz
  exact byContradiction fun no => List.ne_nil_of_mem
    (inside σ (fun _ _ => rfl) i m ⟨hs,ht,no,nz⟩) empty

theorem Setup.nearby_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge)
    (ρ : Bits G v x l c) (small : ∀ i ∈ P.bc, (fs.flatMap (P.collarAt i)).length < 18) :
    ∃ σ, Frozen P.bc ρ σ ∧
      (P.exitAt σ ∨ (∃ i ∈ P.bc, P.exitAt (toggleAt i σ)) ∨
        ∃ j, j ∉ P.bc ∧ (∀ r ∈ P.bc, toggleAt j σ r = σ r) ∧ P.earlyWitness (toggleAt j σ)) := by
  obtain ⟨σ,fr,h⟩ := P.choose_local surface links fill ρ (fun _ m => m) small
  refine ⟨σ,fr,?_⟩
  by_cases hs : P.live σ
  · obtain ⟨i,m,_,⟨r,k⟩,e⟩ := P.boundary_alternative hs surface links
    rcases e with e|⟨ht,_⟩
    · exact .inr (.inl ⟨i,m,e⟩)
    obtain ⟨_,j,out,stay,dead,win⟩ := P.next_witness ((h i m hs ht).resolve_left (by omega))
    exact .inr (.inr ⟨j,out,stay,dead,win⟩)
  · exact .inl (P.exit_of_dead hs)

end Xinghan.Joint
