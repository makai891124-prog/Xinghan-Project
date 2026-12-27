import ThirteenReusePorts

/-! 两个方向若退到同一扇门，门旁有相反的扇区读数。 -/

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


theorem Setup.double_feeds (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (ga : P.gateAt fs i a d) (gz : P.gateAt fs i z u)
    (ra : P.spare σ i a) (ta : P.spare τ i a)
    (rz : P.reserve σ τ i z) (az : a ≠ z)
    (fd : P.feeds σ i a y) (fd' : P.feeds τ i a w) :
    3 ≤ P.reserves fs σ τ i := by
  let R := P.reserve σ τ i
  let S := fun v => R v ∧ v ≠ z
  let T := fun v => R v ∧ v = z
  obtain ⟨H,ny,_⟩ := P.feed_signal hs ht surface links go go' diff ga fd ta.1
  obtain ⟨_,_,yw⟩ := P.feed_signal ht hs surface links go' go (Ne.symm diff) ga fd' ra.1
  have e := P.actual_gate surface ga
  have out : P.owner a ≠ some i := fun h => e.1 (P.owner_tag h).1
  have next : P.outNeighbor i a := ⟨d,e.2.2.1,fun h => e.2.1 (P.owner_tag h).1⟩
  have h := P.two_sectors surface links out next S
    (fun a => fanBit (P.history σ a)) ⟨.inl ra,az⟩ fd'.2.2.1 fd'.1 yw fd.2.2.1 fd.1 ny
    (fun _ _ za ab bz ma mb => P.hinge_fan hs go za ab bz ma mb H)
  have k := (P.flagCount_one T hs surface gz ⟨rz,rfl⟩).1
  have add (L : List (Edge V)) : lineSum (fun k _ => unitOf (R k)) L =
      lineSum (fun k _ => unitOf (S k)) L + lineSum (fun k _ => unitOf (T k)) L := by
    induction L with
    | nil => simp [lineSum]
    | cons v L ih =>
      obtain ⟨r,t⟩ := v
      have eq : unitOf (R r) = unitOf (S r) + unitOf (T r) := by
        by_cases ha : r = z <;> simp [S,T,unitOf,ha]
      simp only [line_cons,eq,ih]
      omega
  unfold Setup.reserves
  rw [add]
  omega

/-- 任意两个相反方向，各自只要求本行与单翻邻行。 -/
theorem Setup.outer_signal (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ))
    (ht : P.live τ) (ht' : P.live (toggleAt i τ))
    (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.outerSum fs σ i ≠ 0) (nz' : P.outerSum fs τ i ≠ 0)
    (cap : P.reserves fs σ τ i < 3) :
    ∃ z u, P.gateAt fs i z u ∧ P.ext i z ∧
      (P.alignedAt σ z ∨ P.alignedAt τ z) ∧ P.syncH σ z = 1 := by
  obtain ⟨z,a,pair⟩ := P.first_change hs hs' surface links nz
  obtain ⟨w,b,pair'⟩ := P.first_change ht ht' surface links nz'
  obtain ⟨u,d,gz,ga⟩ := pair.1
  obtain ⟨e,_,gw,_⟩ := pair'.1
  have ez := (Walk.ends pair.2.1).1
  have ew := (Walk.ends pair'.2.1).1
  have share {q r} (g : P.gateAt fs i q r) : P.syncH σ q = P.syncH τ q :=
    P.equal_H hs ht (P.finite.2 _ _ (P.actual_gate surface g).2.2.1).1
  apply byContradiction
  intro no
  have guard {q r} (g : P.gateAt fs i q r) (eq : P.ext i q)
      (h : P.alignedAt τ q ∧ P.syncH τ q = 1) : False :=
    no ⟨q,r,g,eq,.inr h.1,(share g).trans h.2⟩
  have za := P.port_spares hs hs' ht surface links go go' same same' diff pair
    (fun h => guard gz ez h)
  have wb := P.port_spares ht ht' hs surface links go' go same' same (Ne.symm diff) pair'
    (fun h => no ⟨w,e,gw,ew,.inl h.1,h.2⟩)
  let R := P.reserve σ τ i
  have left := P.reuse_ports hs surface diff pair pair' R cap
    (.inl za.1) (.inl za.2) (.inr wb.1) (.inr wb.2)
  have right := P.reuse_ports ht surface (Ne.symm diff) pair' pair R cap
    (.inr wb.1) (.inr wb.2) (.inl za.1) (.inl za.2)
  have only := P.two_limit hs surface R cap gz ga (.inl za.1) (.inl za.2) pair.2.2.1
  obtain ⟨q,t,y,g,r,fd⟩ := P.first_relay hs hs' surface links nz
    (fun _ _ k h => left _ _ k (.inl h))
  obtain ⟨q',t',y',g',r',fd'⟩ := P.first_relay ht ht' surface links nz'
    (fun _ _ k h => right _ _ k (.inr h))
  have qa : q = a := (only q t g (.inl r)).resolve_left (by
    rintro rfl
    exact guard g ez (P.dual_aligned hs hs' ht surface links go go' same same'
      diff g fd (left _ _ g (.inl r))))
  have qa' : q' = a := (only q' t' g' (.inr r')).resolve_left (by
    rintro rfl
    have h := P.dual_aligned ht ht' hs surface links go' go same' same (Ne.symm diff)
      g' fd' (right _ _ g' (.inr r'))
    exact no ⟨_,_,g',ez,.inl h.1,h.2⟩)
  subst q
  subst q'
  exact Int.not_le.mpr cap (P.double_feeds hs ht surface links go go' diff ga gz r r'
    (.inl za.1) (Ne.symm pair.2.2.1) fd fd')

end Xinghan.Joint
