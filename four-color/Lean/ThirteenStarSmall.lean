import ThirteenStarShare

/-! 单点入口数必为偶数。若少于六，有且只有一个对面的点可以吸收例外。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


variable (t : StarRun P Q R j p₀ q₀)

theorem Panel.enter_pos (P : Panel G v x l f c)
    (surf : Surface (cut G v).edge x fs) (out : P.outBC j)
    (on : P.onBit j u) (m : CyclicFace fs u z w) : 0 < P.degreeAD fs u := by
  obtain ⟨a,b,k,ad⟩ := P.before_ad surf out on m
  have h : (b,u) ∈ P.entries fs u :=
    List.mem_filter.mpr ⟨cyclic_side k, decide_eq_true (show P.into u _ from ⟨rfl,ad⟩)⟩
  exact List.length_pos_of_mem h

theorem StarRun.small_or_six (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.blue u) (m : CyclicFace fs u z w) :
    P.degreeAD fs u = 6 ∨
      ((P.degreeAD fs u = 2 ∨ P.degreeAD fs u = 4) ∧
       ¬(t.flip.front u).mid.insideBC ∧ t.exceptional fs u) := by
  have lo := P.enter_pos surf t.out p.1 m
  have hi := t.share surf len p p
  have k := t.ring_balance surf len p
  unfold scale at k
  split at k
  · exact .inl (by omega)
  rename_i h
  simp only [not_or,not_not] at h
  by_cases e : P.degreeAD fs u = 6
  · exact .inl e
  exact .inr ⟨by omega,h⟩

theorem StarRun.only_six (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.blue u) (q : t.blue z)
    (n : P.degreeAD fs u = 6) (m : CyclicFace fs z a b) : z = u := by
  have h := t.share surf len p q
  have k := P.enter_pos surf t.out q.1 m
  by_cases e : u = z
  · exact e.symm
  simp [e] at h
  omega

theorem StarRun.special (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.blue u) (exc : t.exceptional fs u) :
    ∃ z a, CyclicFace fs u z a ∧ t.flip.blue z ∧ (t.front z).mid.insideBC ∧
      P.degreeAD fs z = 6 ∧
      ∀ y b d, CyclicFace fs y b d → t.flip.blue y → y = z := by
  obtain ⟨z,a,m,on,h⟩ := exc
  have k := t.blue_step p on (edges_of_cyclic surf m).1
  have n := t.flip.small_or_six surf len k (cyclic_next m)
  have f := n.resolve_right (fun s => s.2.1 h)
  exact ⟨z,a,m,k,h,f,fun _ _ _ m' r => t.flip.only_six surf len k r f m'⟩

theorem Panel.gap_outer (P : Panel G v x l f c)
    (surf : Surface (cut G v).edge x fs) (out : P.outBC j)
    (p : P.onBit j u) (q : P.onBit j z) (m : CyclicFace fs u z w) : (P.frame w).ad := by
  obtain ⟨ab,bd,da⟩ := edges_of_cyclic surf m
  exact ((P.frame_mixed ab bd da).1.resolve_left
    (fun e => (P.frame_good _).mp e (out _ p).1)).resolve_left
    (fun e => (P.frame_good _).mp e (out _ q).1)

theorem StarRun.gap_a (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.blue u) (on : P.onBit j z)
    (h : (t.front z).mid.insideBC) (m : CyclicFace fs u z a) : (t.front a).now.la := by
  have k := t.aligned surf len m (.inl p.1)
  have ad := t.outer_now (P.gap_outer surf t.out p.1 on m)
  have qr := ViewPair.aligned_rot (ViewPair.aligned_rot k)
  have fx := ViewPair.aligned_outer qr ad
  have n := ViewPair.other_cyan k.2.1 p.2 (t.front_bc on)
  obtain ⟨r,_,y⟩ := ViewPair.aligned_full k p.2 ad
  have ac := (ViewPair.phase_bc qr.2.1 fx p.2 n y).2.2 h
  have q := ac.1 ((ViewPair.six_rotate _ _ _).trans r)
  exact fx.resolve_right (fun g => g.2.1 q)

theorem StarRun.gap_d (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.blue u) (on : P.onBit j z)
    (h : (t.front z).mid.insideBC) (m : CyclicFace fs u d z) : (t.front d).now.ld := by
  have k := t.aligned surf len m (.inl p.1)
  have ad := P.gap_outer surf t.out on p.1 (cyclic_next (cyclic_next m))
  have qr := ViewPair.aligned_rot k
  have fx := ViewPair.aligned_outer qr (t.outer_now ad)
  have n := ViewPair.other_cyan (ViewPair.patch_rotate (ViewPair.patch_turn k.2.1))
    p.2 (t.front_bc on)
  have y := t.root_mark surf len m p
  have rev := ViewPair.aligned_flip (ViewPair.aligned_rot qr)
  have blue := t.blue_step p on ((cut G v).symm (edges_of_cyclic surf m).2.2)
  have r := (ViewPair.aligned_full rev blue.2 (t.flip.outer_now ad)).2.1
  have seq := ViewPair.patch_turn k.2.1
  have ac := (ViewPair.phase_bc seq fx p.2 n y).2.2 h
  have z0 : (t.front d).six (t.front u) (t.front z) = 0 := by
    rw [ViewPair.six_turn,← ViewPair.six_rotate (t.front z),r,Int.neg_zero]
  have q := ac.2 z0
  exact fx.resolve_left (fun g => g.2.1 q)

end Xinghan.Joint
