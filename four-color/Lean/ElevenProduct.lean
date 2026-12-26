import ElevenJoin
import ElevenMixedCenter
import ElevenFanPair

/-! 同一张八项表不能在一次本位翻动的两端都承担非零净量。 -/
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

theorem Setup.eight_next_zero (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8) :
    P.net fs (toggleAt i σ) i = 0 := by
  apply byContradiction
  intro other
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have flip : P.out (toggleAt i σ) i ≠ toggleAt i σ i := fun h => other (P.net_zero fs h)
  have eq := (P.only_outer_eight ht surface flip small).2
  obtain ⟨_,_,b,d,_,_,g,ev,_⟩ := P.all_eight_pair hs ht surface links nz small
  obtain ⟨u,z,g',uz,ev'⟩ := P.outer_event (σ := toggleAt i σ) (i := i) surface (by omega)
  have bd := P.actual_gate surface g
  by_cases op : P.opposed fs σ i
  · have same := P.events_share_center hs ht surface links op nz small g ev g' ev'
    subst z
    exact P.same_center_impossible hs ht surface links go bd uz ev ev'
      (fun a => P.heightSix σ i a = 0) (P.event_center hs bd ev)
      (P.oct_center_count hs ht surface links op nz small)
  have fresh := P.event_dark ht uz ev'
  have off : ¬ P.alignedAt (toggleAt i σ) u :=
    mt (P.align_iff ht uz).mp fresh.1
  have old : ¬ P.alignedAt σ u := by
    have back := P.switched_event ht (i := i) (by rw [toggle_inverse]; exact hs) flip
      (by rw [toggle_inverse]; exact go) uz ev' off
    rwa [toggle_inverse] at back
  have key : P.darkCenter σ i z :=
    ⟨mt (P.align_iff hs uz).mpr old,(P.center_same hs ht (P.collar_symm uz)).mpr fresh.2⟩
  have count := P.mixed_center_count hs ht surface op nz small
  have hit := P.event_dark hs bd ev
  have same := (P.flagCount_one (P.darkCenter σ i) hs surface g.symm hit).2 count z u g'.symm key
  subst z
  exact P.same_center_impossible hs ht surface links go bd uz ev ev' _ hit count

theorem Setup.eight_product (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (small : (fs.flatMap (P.collarAt i)).length ≤ 8) :
    P.net fs σ i * P.net fs (toggleAt i σ) i = 0 := by
  by_cases nz : P.net fs σ i = 0
  · simp [nz]
  simp [P.eight_next_zero hs ht surface links nz small]

end Xinghan.Joint
