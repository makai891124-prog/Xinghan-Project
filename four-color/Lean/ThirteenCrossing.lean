import ThirteenRecords

/-! 把交点和对边两端都拉回原图上同一行的十时刻记录。 -/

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

open Xinghan.Ten (Time)

def tape10 (g : Time → Ink) := prefix5 g ++ [g 5,g 6,g 7,g 8,g 9]

theorem Panel.join_word (P : Panel G v x l f c) (Q : Panel G v x l f c')
    {η : Bits G v x l c'} (eq : P.half σ = Q.start η) (a : V) :
    tape10 (P.history σ a) = linked5 (P.history σ a) (Q.history η a) := by
  unfold tape10 linked5
  apply congrArg (prefix5 (P.history σ a) ++ ·)
  unfold history Ten.tape
  rw [eq]
  rfl

def Panel.beat (P : Panel G v x l f c) (σ : Bits G v x l c) (u : V) :=
  P.start σ u = f B ∧ P.half σ u = f D ∧ P.send (P.half σ) u = f C ∧
  Reach (cut G v).edge (P.half σ) (x Seat.r) u ∧
  tape10 (P.history σ u) = [B,C,D,B,C,D,B,C,D,B]

theorem Panel.ended_trace (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (go : P.bothSteps Q ι κ id) (cutting : P.cutPair j ι κ)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (t : P.ended Q j ι a b d) (η : Bits G v x l c') :
    P.beat (ι η) d ∧
    (P.slice Q ι a).pattern (P.slice Q ι b) (tape10 (P.history (ι η) a))
      (tape10 (P.history (ι η) b)) := by
  have ma := (P.finite.2 _ _ ab).1
  have mb := (P.finite.2 _ _ bd).1
  have md := (P.finite.2 _ _ da).1
  have ra := P.row_readout Q bad go cutting (P.adjacent_row cutting.1 t.2 da) ma η
  have rb := P.row_readout Q bad go cutting
    (P.adjacent_row cutting.1 t.2 ((cut G v).symm bd)) mb η
  have rd := P.row_readout Q bad go cutting (.inl t.2) md η
  have one := P.all_live_of_bad bad (ι η)
  have two := Q.all_live_of_bad bad η
  have eq : P.half (ι η) = Q.start η := go.1 η
  constructor
  · have z := t.1.1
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
  · rw [P.join_word Q eq a,P.join_word Q eq b]
    exact ViewPair.read_pair t.1 ra rb (P.open_time one ma).arc (Q.open_time two ma).arc
      (P.open_time one mb).arc (Q.open_time two mb).arc (P.hist_ne one ab) (Q.hist_ne two ab)

def Panel.contactAt (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j : K G v x l c) (p₀ : Bool) (d : V) :=
  P.onBit j d ∧ Reach (cut G v).edge c' (x Seat.r) d ∧
  (∀ η, Q.start η d = f D) ∧
  (∀ σ : Bits G v x l c, σ j = p₀ → P.beat σ d) ∧
  ∃ (a b : V) (m n : ViewPair), (cut G v).edge a b ∧ (cut G v).edge b d ∧ (cut G v).edge d a ∧
    ∀ σ : Bits G v x l c, σ j = p₀ →
      m.pattern n (tape10 (P.history σ a)) (tape10 (P.history σ b))

theorem Panel.crossing (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (rim : RimLaw (cut G v).edge x)
    (same : Same (lanePin x l) c c') (through : P.throughAll Q) (out : P.outBC j)
    {p₀ q₀ : Bool} (ne : p₀ ≠ q₀)
    (outRow : ∀ σ, P.leads Q σ ↔ σ j = p₀) (inRow : ∀ σ, P.comes Q σ ↔ σ j = q₀) :
    ∃ d, P.contactAt Q j p₀ d := by
  obtain ⟨ι,κ,go,_,_,s,t⟩ := P.through_code Q bad same through
  have fwd : P.rowSet j p₀ ι := fun σ => (outRow σ).symm.trans (s σ)
  have back : P.rowSet j q₀ κ := fun σ => (inRow σ).symm.trans (t σ)
  have h : P.cutPair j ι κ := ⟨out,p₀,q₀,ne,fwd,back⟩
  obtain ⟨a,b,d,ab,bd,da,stop⟩ := P.locate_contact Q bad go h rim
  have recs := P.ended_trace Q bad go h ab bd da stop
  have path := (Q.frame_root (Q.all_live_of_bad bad (fun _ => false))
    (P.finite.2 _ _ da).1).mp stop.1.1.2.2
  refine ⟨d,stop.2,path,?_,?_,a,b,P.slice Q ι a,P.slice Q ι b,ab,bd,da,?_⟩
  · intro η
    exact (congrFun (go.1 η) d).symm.trans (recs η).1.2.1
  · intro σ k
    obtain ⟨η,rfl⟩ := (fwd σ).mp k
    exact (recs η).1
  · intro σ k
    obtain ⟨η,rfl⟩ := (fwd σ).mp k
    exact (recs η).2

end Xinghan.Joint
