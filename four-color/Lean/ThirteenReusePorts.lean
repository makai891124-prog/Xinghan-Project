import ThirteenFirstChange

/-!
# 在两份起点之间复用门对

若每个方向的第一次换门都只遇到备用门，且总共不足三次备用出现，
两个无序门对必同。第二份起点的内点可以直接在第一份单翻后的图上使用。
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


theorem Setup.two_limit (P : Setup G v x l f c)
    (hs : P.live σ) (surface : Surface (cut G v).edge x fs)
    (R : V → Prop)
    (cap : lineSum (fun u _ => unitOf (R u)) (fs.flatMap (P.collarAt i)) < 3)
    (ga : P.gateAt fs i a d) (gb : P.gateAt fs i b e)
    (ra : R a) (rb : R b) (ne : a ≠ b) :
    ∀ z w, P.gateAt fs i z w → R z → z = a ∨ z = b := by
  intro z w gate rz
  apply or_iff_not_imp_left.mpr
  intro za
  exact byContradiction fun zb => Int.not_le.mpr cap
    (P.three_flags hs surface R ga gb gate ra rb rz ne (Ne.symm za) (Ne.symm zb))

theorem Setup.port_spares (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ)) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (ports : P.portPair fs σ i z a) (off : ¬ (P.alignedAt τ z ∧ P.syncH τ z = 1)) :
    P.spare σ i z ∧ P.spare σ i a := by
  obtain ⟨⟨u,_,gate,_⟩,path,_,hit,y,my,cy,zy,ay⟩ := ports
  have both := P.along_dual (P.bc_iff.mpr ⟨y,my⟩) path
  exact ⟨P.dual_spare hs hs' both,hit,fun act => off
    (P.dual_aligned hs hs' ht surface links go go' same same' diff gate
      ⟨my,cy,zy,a,ay,act⟩ both)⟩

theorem Setup.reuse_ports (P : Setup G v x l f c)
    (hs : P.live σ) (surface : Surface (cut G v).edge x fs)
    (diff : σ i ≠ τ i)
    (ports : P.portPair fs σ i z a) (other : P.portPair fs τ i w b)
    (R : V → Prop)
    (cap : lineSum (fun u _ => unitOf (R u)) (fs.flatMap (P.collarAt i)) < 3)
    (rz : R z) (ra : R a) (rw : R w) (rb : R b) :
    ∀ h t, P.gateAt fs i h t → R h → P.dualHit σ i h := by
  obtain ⟨⟨u,d,gz,ga⟩,walk,za,hit,_⟩ := ports
  obtain ⟨⟨v',e,gw,gb⟩,_,wb,_,y,my,cy,wy,by'⟩ := other
  have only := P.two_limit hs surface R cap gz ga rz ra za
  have attach : (cut G v).edge z y ∧ (cut G v).edge a y := by
    rcases only w v' gw rw with rfl|rfl <;> rcases only b e gb rb with rfl|rfl
    · exact (wb rfl).elim
    · exact ⟨wy,by'⟩
    · exact ⟨by',wy⟩
    · exact (wb rfl).elim
  have both := P.along_dual (P.bc_iff.mpr ⟨y,my⟩) walk
  have eq : toggleAt i σ i = τ i := (Bool.eq_not_of_ne (Ne.symm (P.toggle_diff i σ))).trans
    (Bool.eq_not_of_ne (Ne.symm diff)).symm
  have c' := ((P.bit_eq (P.owner_tag my).2).mpr eq).trans cy
  have out := fun m => (P.actual_gate surface ga).1 (P.owner_tag (i := i) m).1
  have ac : Two (P.start (toggleAt i σ)) (f A) (f C) a := by
    unfold Two
    rw [← P.outer_common_color (P.bc_iff.mpr ⟨y,my⟩) σ out]
    exact hit.ends
  intro h t gate paid
  rcases only h t gate paid with rfl|rfl
  · exact both
  exact ⟨hit,(both.2.step (.inl attach.1) (.inr c')).step (.inr attach.2) ac⟩

end Xinghan.Joint
