import ThirteenDirect

/-!
# 一次外部直达或两次备用出现

不借用第三份实现。如果两行都没有外部的直达事件，沿第一次换门
得到的两个备用入口即使同点，也必须分属不同扇区。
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


theorem Setup.spare_pair (P : Setup G v x l f c)
    (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (nz : P.outerSum fs σ i ≠ 0) (no : ¬ P.direct fs σ i) :
    ∃ z u, P.gateAt fs i z u ∧ P.spare σ i z ∧
      ((∃ a d, P.gateAt fs i a d ∧ P.spare σ i a ∧ z ≠ a) ∨ ∃ y, P.feeds σ i z y) := by
  obtain ⟨z,a,⟨u,d,gz,ga⟩,path,za,hit,y,my,cy,zy,ay⟩ :=
    (P.first_or_direct hs surface links nz).resolve_left no
  have spare : P.spare σ i z :=
    ⟨P.along_link path (fun _ _ => rfl),fun act => no ⟨z,u,gz,path,act⟩⟩
  refine ⟨z,u,gz,spare,?_⟩
  by_cases h : P.acts σ i a
  · exact .inr ⟨y,my,cy,zy,a,ay,h⟩
  exact .inl ⟨a,d,ga,⟨hit,h⟩,za⟩

theorem Setup.one_spare (P : Setup G v x l f c)
    (hs : P.live σ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (nz : P.outerSum fs σ i ≠ 0) (no : ¬ P.direct fs σ i)
    {R : V → Prop} (include' : ∀ a, P.spare σ i a → R a) :
    1 ≤ lineSum (fun a _ => unitOf (R a)) (fs.flatMap (P.collarAt i)) ∧
    (lineSum (fun a _ => unitOf (R a)) (fs.flatMap (P.collarAt i)) = 1 →
      ∃ z u y, P.gateAt fs i z u ∧ P.spare σ i z ∧ P.feeds σ i z y) := by
  obtain ⟨z,u,gz,r,k⟩ := P.spare_pair hs surface links nz no
  have count := P.flagCount_one R hs surface gz (include' z r)
  refine ⟨count.1,fun eq => ?_⟩
  rcases k with ⟨a,d,g,s,ne⟩|⟨y,h⟩
  · exact (ne (count.2 eq a d g (include' a s)).symm).elim
  exact ⟨z,u,y,gz,r,h⟩

theorem Setup.two_spares (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (nz : P.outerSum fs σ i ≠ 0) (nz' : P.outerSum fs τ i ≠ 0)
    (no : ¬ P.direct fs σ i) (no' : ¬ P.direct fs τ i) :
    2 ≤ P.reserves fs σ τ i := by
  have h := P.one_spare hs surface links nz no (R := P.reserve σ τ i) (fun _ => Or.inl)
  have k := P.one_spare ht surface links nz' no' (R := P.reserve σ τ i) (fun _ => Or.inr)
  by_cases lo : P.reserves fs σ τ i = 1
  · obtain ⟨z,u,y,g,r,fd⟩ := h.2 lo
    obtain ⟨a,v,w,ga,t,fd'⟩ := k.2 lo
    have flag : P.reserve σ τ i z := .inl r
    have eq := (P.flagCount_one (P.reserve σ τ i) hs surface g flag).2 lo a v ga (.inr t)
    subst a
    obtain ⟨H,ny,_⟩ := P.feed_signal hs ht surface links go go' diff g fd t.1
    obtain ⟨_,_,yw⟩ := P.feed_signal ht hs surface links go' go (Ne.symm diff) g fd' r.1
    have e := P.actual_gate surface g
    have out : P.owner z ≠ some i := fun h => e.1 (P.owner_tag h).1
    have next : P.outNeighbor i z := ⟨u,e.2.2.1,fun h => e.2.1 (P.owner_tag h).1⟩
    exact P.two_sectors surface links out next (P.reserve σ τ i)
      (fun a => fanBit (P.history σ a)) flag fd'.2.2.1 fd'.1 yw fd.2.2.1 fd.1 ny
      (fun _ _ za ab bz ma mb => P.hinge_fan hs go za ab bz ma mb H)
  unfold Setup.reserves at lo ⊢
  omega

end Xinghan.Joint
