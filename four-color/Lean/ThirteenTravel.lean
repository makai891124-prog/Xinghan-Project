import ThirteenIsolation
import ThirteenCurl

/-! 用同一索引的实际五步过程填充一个方向。 -/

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
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} [Nonempty α] {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}


def Panel.batchPair (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (φ : α → Bits G v x l c) (χ : α → Bits G v x l c') (a : V) : ViewPair :=
  ⟨P.part φ a,Q.part χ a⟩

def Panel.slice (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (φ : α → Bits G v x l c) (a : V) : ViewPair :=
  ⟨P.part φ a,Q.frame a⟩

def Panel.unmovedAD (P : Panel G v x l f c) (φ : α → Bits G v x l c) :=
  ∀ u, (P.part φ u).root ↔ (P.frame u).root

theorem Panel.batch_move (Q : Panel G v x l f c') (h : Q.unmovedAD χ) (a : V) :
    ((Q.lastPart χ a).prevC ↔ (Q.part χ a).prevC) ∧
    ((Q.lastPart χ a).prevNonC ↔ (Q.part χ a).prevNonC) ∧
    ((Q.lastPart χ a).prevBC ↔ (Q.part χ a).prevBC) ∧
    ((Q.lastPart χ a).prevAD ↔ (Q.part χ a).prevAD) := by
  have root := (Frame.tint_root _ _ (Q.frame_good a) (Q.part_sub χ a)).trans (h a).symm
  unfold lastPart
  simp only [Frame.prevNonC,Frame.prevBC,Frame.prevAD,Frame.prevA,Frame.prevC,root]
  simp only [Frame.bc,Frame.tint,and_true]

theorem Panel.leg_of_batch (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (go : P.batch Q φ χ) (h : Q.unmovedAD χ)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (P.batchPair Q φ χ a).leg (P.batchPair Q φ χ b) (P.batchPair Q φ χ d) := by
  have ma := P.batch_disjoint (Q := Q) bad go (P.finite.2 _ _ ab).1
  have ea := P.batch_exclude (Q := Q) bad go ab
  have eb := P.batch_exclude (Q := Q) bad go ((cut G v).symm ab)
  have tw := P.batch_witness (Q := Q) bad go ab bd da
  obtain ⟨i,j,k,n⟩ := Q.batch_move h a
  obtain ⟨o,_,t,w⟩ := Q.batch_move h b
  obtain ⟨u,m,_⟩ := Q.batch_move h d
  simp only [Frame.disjoint,Frame.exclude,i,j,k,n,o,t,w,u,m] at ma ea eb tw
  exact ⟨ma,ea,eb,tw⟩

variable {ι κ : Bits G v x l c' → Bits G v x l c}

theorem Panel.slice_travel (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (go : P.bothSteps Q ι κ id) (h : P.unmovedAD κ)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (P.slice Q ι a).traverse (P.slice Q ι b) (P.slice Q ι d) ∧
    (P.slice Q κ a).swap.traverse (P.slice Q κ b).swap (P.slice Q κ d).swap := by
  have hp : Q.unmovedAD id := fun _ => Iff.rfl
  exact ⟨⟨P.leg_of_batch (Q := Q) bad go.1 hp ab bd da,
    P.leg_of_batch (Q := Q) bad go.1 hp bd da ab,P.leg_of_batch (Q := Q) bad go.1 hp da ab bd⟩,
    Q.leg_of_batch (Q := P) bad go.2.1 h ab bd da,Q.leg_of_batch (Q := P) bad go.2.1 h bd da ab,
    Q.leg_of_batch (Q := P) bad go.2.1 h da ab bd⟩

theorem Panel.slice_route (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (φ : α → Bits G v x l c)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (P.slice Q φ a).route (P.slice Q φ b) (P.slice Q φ d) ∧
    (P.slice Q φ a).swap.route (P.slice Q φ b).swap (P.slice Q φ d).swap := by
  have m := P.frame_mixed ab bd da
  refine ⟨⟨P.part_link φ ab,P.part_link φ bd,P.part_link φ da,?_⟩,
    Q.frame_link ab,Q.frame_link bd,Q.frame_link da,Q.frame_mixed ab bd da⟩
  have w (t : V) := Frame.subset_ad (P.frame_good t) (P.part_sub φ t)
  have w' (t : V) : (P.part φ t).bc ↔ (P.frame t).bc := by
    have := w t
    have := (P.part_sub φ t).1
    have := P.frame_good t
    unfold Frame.good at *
    grind only
  simpa only [Frame.mixed,slice,w,w'] using m

theorem ViewPair.of_traverse {x y z : ViewPair}
    (g : x.now.good ∧ x.mid.good) (j : y.now.good ∧ y.mid.good) (k : z.now.good ∧ z.mid.good)
    (n : x.route y z) (m : x.swap.route y.swap z.swap)
    (l : x.traverse y z) (r : x.swap.traverse y.swap z.swap) : x.triangle y z := by
  have u := Frame.turn_link n.1
  have v := Frame.turn_link n.2.1
  have w := Frame.turn_link n.2.2.1
  have u' := Frame.turn_link m.1
  have v' := Frame.turn_link m.2.1
  have w' := Frame.turn_link m.2.2.1
  simp only [triangle,step,valid,next,route,traverse,leg,swap] at *
  grind only

end Xinghan.Joint
