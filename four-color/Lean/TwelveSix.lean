import TwelveExtra
import TwelveCommon
import TwelveIntegral

/-! 若十步末态也共用非 BC 位，两份记录的必经三点链在同一张图上给出六个不同的公共点。 -/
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


def Setup.threeCuts (P : Setup G v x l f c) (σ : Bits G v x l c) (y z w : V) :=
  P.halfCut σ y ∧ P.halfCut σ z ∧ P.halfCut σ w ∧
    ((P.cutNext σ y z ∧ P.cutNext σ z w) ∨ (P.cutNext σ w z ∧ P.cutNext σ z y))

theorem Setup.triple_order (P : Setup G v x l f c) (hs : P.live σ)
    (pins : P.halfCut σ y ∧ P.halfCut σ z ∧ P.halfCut σ w)
    (yz : (cut G v).edge y z) (zw : (cut G v).edge z w) (diff : y ≠ w) :
    P.threeCuts σ y z w := by
  obtain ⟨hy,hz,hw⟩ := pins
  refine ⟨hy,hz,hw,?_⟩
  exact (P.cut_chain hs hy hz hw yz zw diff).imp
    (fun h => ⟨P.next_from_edge hs hy hz yz h.1,P.next_from_edge hs hz hw zw h.2⟩)
    (fun h => ⟨P.next_from_edge hs hw hz ((cut G v).symm zw) h.1,
      P.next_from_edge hs hz hy ((cut G v).symm yz) h.2⟩)

theorem Setup.common_triple (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (last : Frozen P.bc (P.out σ) (P.out τ)) (nz : P.innerSum fs σ i true ≠ 0) :
    ∃ y z w, P.coilLevel σ y = 7 ∧ P.coilLevel σ z = 8 ∧ P.coilLevel σ w = 9 ∧
      P.coilLevel τ y = 2 ∧ P.coilLevel τ z = 3 ∧ P.coilLevel τ w = 4 ∧
      P.threeCuts σ y z w ∧ P.threeCuts τ y z w ∧
      ∀ d ∈ [y,z,w], P.owner d = some i ∧ P.half σ d = P.half τ d := by
  obtain ⟨_,_,_,_,_,y,z,w,_,_,_,_,_,B,_,sy,sz,sw,h2,h3,h4,_⟩ :=
    P.ordered_stable hs ht surface go go' same same' diff nz
  obtain ⟨_,_,_,hy,hz,hw⟩ := B.levels
  obtain ⟨_,_,zy,zw⟩ := B.step
  have h := P.common_789 hs ht surface go go' same same' diff last zy zw hy hz hw sy
  obtain ⟨_,_,pins⟩ := B.fifth.pins
  obtain ⟨_,yz,ew⟩ := B.fifth.edges
  have ne : y ≠ w := by rintro rfl; omega
  refine ⟨y,z,w,hy,hz,hw,h2,h3,h4,P.triple_order hs pins yz ew ne,
    P.triple_order ht h yz ew ne,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro d (rfl|rfl|rfl)
  · exact ⟨zy.2.1,sy⟩
  · exact ⟨zy.1,sz⟩
  · exact ⟨zw.2.1,sw⟩


def Setup.sixCommon (P : Setup G v x l f c) (σ τ : Bits G v x l c) (i : K G v x l c) :=
  ∃ a b d y z w, [a,b,d,y,z,w].Nodup ∧
    P.coilLevel σ a = 2 ∧ P.coilLevel σ b = 3 ∧ P.coilLevel σ d = 4 ∧
    P.coilLevel σ y = 7 ∧ P.coilLevel σ z = 8 ∧ P.coilLevel σ w = 9 ∧
    P.coilLevel τ a = 7 ∧ P.coilLevel τ b = 8 ∧ P.coilLevel τ d = 9 ∧
    P.coilLevel τ y = 2 ∧ P.coilLevel τ z = 3 ∧ P.coilLevel τ w = 4 ∧
    P.threeCuts σ a b d ∧ P.threeCuts τ a b d ∧ P.threeCuts σ y z w ∧ P.threeCuts τ y z w ∧
    ∀ u ∈ [a,b,d,y,z,w], P.owner u = some i ∧ P.half σ u = P.half τ u

theorem Setup.six_common (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (last : Frozen P.bc (P.out σ) (P.out τ)) (nz : P.innerSum fs σ i true ≠ 0) :
    P.sixCommon σ τ i := by
  obtain ⟨y,z,w,l7,l8,l9,t2,t3,t4,r,s,k⟩ :=
    P.common_triple hs ht surface go go' same same' diff last nz
  have nz' : P.innerSum fs τ i true ≠ 0 := by
    rw [← P.inner_rigid hs ht surface go go' same same']
    exact nz
  obtain ⟨a,b,d,t7,t8,t9,l2,l3,l4,v',u',j⟩ :=
    P.common_triple ht hs surface go' go same' same (Ne.symm diff)
      (fun i h => (last i h).symm) nz'
  refine ⟨a,b,d,y,z,w,?_,l2,l3,l4,l7,l8,l9,t7,t8,t9,t2,t3,t4,u',v',r,s,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,or_false]
    grind only
  · intro h mem
    change h ∈ [a,b,d] ++ [y,z,w] at mem
    rcases List.mem_append.mp mem with m|m
    · exact ⟨(j h m).1,(j h m).2.symm⟩
    · exact k h m

end Xinghan.Joint
