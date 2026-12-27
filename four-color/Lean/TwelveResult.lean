import TwelveFinish
import TwelveSix
import TwelveOuterFull

/-! 将任意长表上的必要条件接到逐位选向。 -/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

open Xinghan.ReturnOrder (Frozen)
variable {ρ : Bits G v x l c}


def Setup.rootPattern (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ τ : Bits G v x l c) (i : K G v x l c) :=
  (∃ o es u a b y z w, Travel (P.innerStep fs σ i) o o es ∧
    (es.map Prod.fst).Nodup ∧ 0 < lineSum (P.debt σ true) es ∧
    P.bothBlocks fs σ i es u a b y z w ∧
    (∃ p q r, es = p ++ (u,a) :: (a,b) :: (q ++ (y,z) :: (z,w) :: r)) ∧
    P.extraCrossings σ τ a b y z w) ∧
  (Frozen P.bc (P.out σ) (P.out τ) → P.sixCommon σ τ i)

theorem Setup.root_pattern (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0) : P.rootPattern fs σ τ i := by
  obtain ⟨o,es,u,a,b,y,z,w,_,loop,nd,pos,_,blocks,sa,sy,sz,sw,_,_,_,p,q,r,h,_⟩ :=
    P.ordered_stable hs ht surface go go' same same' diff nz
  exact ⟨⟨o,es,u,a,b,y,z,w,loop,nd,pos,blocks,⟨p,q,r,h⟩,
    P.extra_crossings hs ht surface go go' same same' diff nz blocks sa sy sz sw⟩,
    fun k => P.six_common hs ht surface go go' same same' diff k nz⟩

/-- 只由对边数和路径所述的必要条件。外项与内项分支均须比较两份起点。 -/
def Setup.pairedPaths (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ τ : Bits G v x l c) (i : K G v x l c) :=
  (14 ≤ (fs.flatMap (P.collarAt i)).length ∧ P.dividesRoads σ i ∧ P.dividesRoads τ i) ∨
  (P.rootPattern fs σ τ i ∧ P.rootPattern fs τ σ i)

theorem Setup.paired_paths (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (a₁ : P.oddRecord fs σ i) (a₂ : P.oddRecord fs τ i) :
    P.pairedPaths fs σ τ i := by
  obtain ⟨_,go,_,_,alt⟩ := a₁
  obtain ⟨_,go',_,_,alt'⟩ := a₂
  have h := P.inner_rigid (all _) (all _) surface go go' same same'
  by_cases even : 2 ∣ P.innerSum fs σ i true
  · have even' : 2 ∣ P.innerSum fs τ i true := h ▸ even
    obtain ⟨o,_,p,_⟩ := alt.resolve_right (fun t => t.2.1 even)
    obtain ⟨o',_,q,_⟩ := alt'.resolve_right (fun t => t.2.1 even')
    exact .inl ⟨P.outer_pair_fourteen (all σ) (all _) (all τ) surface links go go'
      same same' diff (by omega) (by omega),p,q⟩
  · exact .inr ⟨P.root_pattern (all _) (all _) surface go go' same same' diff (by omega),
      P.root_pattern (all _) (all _) surface go' go same' same (Ne.symm diff) (by omega)⟩


theorem Setup.nonzero_paths (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nz' : P.net fs τ i ≠ 0) :
    P.pairedPaths fs σ τ i := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out τ i ≠ τ i := fun h => nz' (P.net_zero fs h)
  have eq := P.inner_rigid (all σ) (all τ) surface go go' same same'
  by_cases zero : P.innerSum fs σ i true = 0
  · have := P.integer_balance (all σ) surface go true
    have := P.integer_balance (all τ) surface go' true
    have a : P.outerSum fs σ i ≠ 0 := by omega
    have b : P.outerSum fs τ i ≠ 0 := by omega
    exact .inl ⟨P.outer_pair_fourteen (all σ) (all _) (all τ) surface links go go'
      same same' diff a b,(P.road_pair (all σ) (all _) surface a).1,
      (P.road_pair (all τ) (all _) surface b).1⟩
  · exact .inr ⟨P.root_pattern (all _) (all _) surface go go' same same' diff zero,
      P.root_pattern (all _) (all _) surface go' go same' same (Ne.symm diff) (by omega)⟩

/-- 用空间条件选出一种在所有其余长位取值下都安全的初值。 -/
theorem Setup.protected_direction (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (block : ∀ σ τ, P.reducedTen fs ρ σ → P.reducedTen fs ρ τ →
      σ i ≠ τ i → ¬ P.pairedPaths fs σ τ i) :
    ∃ b : Bool, ∀ σ, P.reducedTen fs ρ σ → σ i = b → P.net fs σ i = 0 := by
  by_cases yes : ∃ σ, P.reducedTen fs ρ σ ∧ σ i = false ∧ P.net fs σ i ≠ 0
  · obtain ⟨σ,s,h,n⟩ := yes
    refine ⟨true,?_⟩
    intro τ t e
    apply byContradiction
    intro m
    have diff : σ i ≠ τ i := by simp [h,e]
    exact block σ τ s t diff (P.nonzero_paths all surface links s.1 t.1 diff n m)
  · exact ⟨false,fun σ s k => byContradiction fun n => yes ⟨σ,s,k,n⟩⟩

theorem Setup.paths_double (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (block : ∀ i ∈ P.bc, 12 ≤ (fs.flatMap (P.collarAt i)).length →
      ∀ σ τ, P.reducedTen fs ρ σ → P.reducedTen fs ρ τ →
      σ i ≠ τ i → ¬ P.pairedPaths fs σ τ i) : DoubleUse G v := by
  apply byContradiction
  intro bad
  have all : ∀ τ, P.live τ := fun τ => byContradiction fun h => bad (P.wins (P.exit_of_dead h))
  obtain ⟨i,m,long,pair⟩ := P.paired_long bad surface links ρ
  obtain ⟨b,safe⟩ := P.protected_direction all surface links (block i m long)
  obtain ⟨σ,red,h,_,_,⟨r,k⟩,_⟩ := pair b
  have := safe σ red h
  omega

end Xinghan.Joint
