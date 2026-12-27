import ThirteenStarCorner
import ThirteenCrossing

/-! 取等时，每个在表中出现的本位点在以 B 出发的整批里都共用同一个字。 -/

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

theorem Panel.b_turn (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (go : P.bothSteps Q ι κ id) (cutting : P.cutPair j ι κ)
    (on : P.onBit j d) (md : d ∈ l) (z : (P.slice Q ι d).contact)
    (η : Bits G v x l c') : P.beat (ι η) d := by
  have rd := P.row_readout Q bad go cutting (.inl on) md η
  have one := P.all_live_of_bad bad (ι η)
  have two := Q.all_live_of_bad bad η
  have eq : P.half (ι η) = Q.start η := go.1 η
  have ac := ViewPair.contact_word rd z (P.open_time one md).arc (Q.open_time two md).arc
  have row : P.history (ι η) d 0 = B := (rd.2.2.2.1 z.1).1
  have mid : Q.history η d 0 = D := (rd.2.2.2.2.2.2.2 z.2).2
  have e0 : f (P.history (ι η) d 0) = P.start (ι η) d := P.history_ink one 0 (by decide) d
  have e5 : f (Q.history η d 0) = Q.start η d := Q.history_ink two 0 (by decide) d
  have e10 : f (Q.history η d 5) = Q.half η d := Q.read_five two
  have path := (Q.frame_root two md).mp z.2.2
  refine ⟨e0.symm.trans (congrArg f row),?_,?_,?_,(P.join_word Q eq d).trans ac.1⟩
  · rw [eq]
    exact e5.symm.trans (congrArg f mid)
  · rw [eq]
    exact e10.symm.trans (congrArg f ac.2)
  · rw [eq]
    exact path

theorem StarRun.outer_now (ad : (P.frame a).ad) : (P.slice Q t.ι a).now.ad := by
  have off : ¬ P.onBit j a := fun r => (P.frame_good _).mp ad (t.out _ r).1
  change (P.part t.ι a).ad
  rwa [P.row_off t.h off]

theorem StarRun.contact (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (on : P.onBit j u) (m : CyclicFace fs u z w)
    (blue : (P.part t.ι u).lb) : (P.slice Q t.ι u).contact := by
  obtain ⟨b,d,y,ad⟩ := P.before_ad surf t.out on m
  obtain ⟨ab,bd,da⟩ := edges_of_cyclic surf y
  have hit : P.touches j (u,b,d) := .inl on
  have pos := t.full_cyclic ((t.tight surf).mp len) y hit
  exact (ViewPair.first_full (t.pair ab bd da hit) (t.law ab bd da) (t.flip.law ab bd da)
    blue (t.outer_now ad) pos).2.2

theorem StarRun.all_beats (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (on : P.onBit j u) (m : CyclicFace fs u z w)
    (blue : (P.part t.ι u).lb) (η : Bits G v x l c') : P.beat (t.ι η) u :=
  P.b_turn Q t.bad t.go t.cut_pair on (P.finite.2 _ _ (edges_of_cyclic surf m).1).1
    (t.contact surf len on m blue) η

theorem StarRun.either_beat (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (on : P.onBit j u) (m : CyclicFace fs u z w) :
    ((P.part t.ι u).lb ∧ ∀ η, P.beat (t.ι η) u) ∨
    ((P.part t.ι' u).lb ∧ ∀ η, P.beat (t.ι' η) u) := by
  rcases P.row_marked t.cut_pair on with ⟨a,_⟩|⟨_,b⟩
  · exact .inl ⟨a,t.all_beats surf len on m a⟩
  rw [P.same_part u t.k t.h'] at b
  exact .inr ⟨b,t.flip.all_beats surf len on m b⟩

include t in
theorem StarRun.outer_fixed (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (m : CyclicFace fs a b d)
    (hit : P.touches j (a,b,d)) (off : ¬P.onBit j a) : (P.frame a).fixedAD := by
  obtain ⟨ab,bd,da⟩ := edges_of_cyclic surf m
  obtain ⟨ad,out⟩ := (P.star_near t.out ab bd da hit).1.resolve_left off
  have pos := t.full_cyclic ((t.tight surf).mp len) m hit
  have gt : 0 < t.mark (a,b,d) + t.flip.mark (a,b,d) := by rw [show t.mark (a,b,d) + t.flip.mark (a,b,d) = 2 from pos]; decide
  have r := ViewPair.fixed_outer (t.pair ab bd da hit) (t.law ab bd da)
    (t.flip.law ab bd da) (t.outer_now ad) out gt
  change (P.part t.ι a).fixedAD at r
  rwa [P.row_off t.h off] at r

end Xinghan.Joint
