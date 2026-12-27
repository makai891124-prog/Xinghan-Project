import ThirteenAdRun

/-! 翻读一张面上的侧别。只改变标签的读法，不向返程强加出发时的其余自由位。 -/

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


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {θ : Bool}


def Frame.relabel (u : Frame) (θ : Bool) : Frame :=
  {u with side := if θ then ¬u.side else u.side}

theorem Frame.relabel_false (u : Frame) : u.relabel false = u := rfl

theorem Frame.relabel_link {u v : Frame} (e : u.link v) (θ : Bool) :
    (u.relabel θ).link (v.relabel θ) := by
  refine ⟨e.1,e.2.1,fun s t => ?_⟩
  cases θ
  · exact e.2.2 s t
  exact not_congr (e.2.2 s t)

def Panel.readable (P : Panel G v x l f c) (j : K G v x l c) (θ : Bool) (a : V) : Prop :=
  if θ then P.onBit j a ∨ (P.frame a).bc ∨ ((P.frame a).a ∧ (P.frame a).d)
  else ¬ P.onBit j a

variable (run : AdRun P Q j p₀ q₀)


def AdRun.view (θ : Bool) (a : V) : ViewPair :=
  ⟨(P.part run.ι a).relabel θ,Q.frame a⟩

theorem AdRun.view_off (m : ¬ P.onBit j a) :
    run.view false a = P.see Q a := by
  simp only [view,Frame.relabel_false,P.row_off run.h m]
  rfl

theorem AdRun.pair_value (on : P.onBit j a) :
    ((P.part run.ι a).a ↔ if P.rSide a then (P.part run.κ a).a else (P.part run.κ a).d) ∧
    ((P.part run.ι a).d ↔ if P.rSide a then (P.part run.κ a).d else (P.part run.κ a).a) ∧
    ¬ ((P.part run.ι a).a ∧ (P.part run.ι a).d) := by
  let i : Bits G v x l c' := fun _ => false
  have one (k : Ink) : (∃ η, P.start (run.ι η) a = f k) ↔ P.start (run.ι i) a = f k :=
    ⟨fun ⟨η,z⟩ => (P.row_const run.h on i η).trans z,fun z => ⟨i,z⟩⟩
  have two (k : Ink) : (∃ η, P.start (run.κ η) a = f k) ↔ P.start (run.κ i) a = f k :=
    ⟨fun ⟨η,z⟩ => (P.row_const run.k on i η).trans z,fun z => ⟨i,z⟩⟩
  have ne : f A ≠ f D := fun e => nomatch P.chart.separate e
  obtain ⟨ad,eq⟩ := run.relation a on
  have color : P.start (run.ι i) a = P.start (run.κ i) a ↔ P.rSide a := by
    rw [P.at_tag on,P.row_eq run.h i,P.row_eq run.k i,eq]
  have := P.ad_two (P.frame_ad.mp ad) (run.ι i)
  have := P.ad_two (P.frame_ad.mp ad) (run.κ i)
  simp only [Panel.part,one,two]
  grind only

theorem AdRun.prev_control (on : P.onBit j a) :
    ((P.lastPart run.κ a).prevC ↔ (run.view true a).now.prevC) ∧
    ((P.lastPart run.κ a).prevNonC ↔ (run.view true a).now.prevNonC) ∧
    ((P.lastPart run.κ a).prevBC ↔ (run.view true a).now.prevBC) ∧
    ((P.lastPart run.κ a).prevAD ↔ (run.view true a).now.prevAD) := by
  have ad := (run.relation _ on).1
  have free := P.frame_free.mp (show tag _ _ _ _ ≠ none from
    fun no => by unfold Panel.onBit at on; rw [on] at no; contradiction)
  have good := P.frame_good a
  have first := P.part_sub run.ι a
  have last := P.part_sub run.κ a
  have hit := run.pair_value on
  have side : (P.frame a).side ↔ P.rSide a := Iff.rfl
  have side' : (P.part run.ι a).side ↔ P.rSide a := Iff.rfl
  simp only [view,Panel.lastPart,Frame.prevNonC,Frame.prevBC,Frame.prevAD,Frame.prevA,
    Frame.prevC,Frame.relabel,ite_true,Frame.root,Frame.tint,Frame.good,Frame.subset,
    Frame.ad,Frame.bc,side,side'] at *
  grind only

theorem AdRun.prev_read (h : P.readable j θ a) :
    ((P.lastPart run.κ a).prevC ↔ (run.view θ a).now.prevC) ∧
    ((P.lastPart run.κ a).prevNonC ↔ (run.view θ a).now.prevNonC) ∧
    ((P.lastPart run.κ a).prevBC ↔ (run.view θ a).now.prevBC) ∧
    ((P.lastPart run.κ a).prevAD ↔ (run.view θ a).now.prevAD) := by
  by_cases on : P.onBit j a
  · cases θ
    · exact (h on).elim
    exact run.prev_control on
  have root := Frame.tint_root _ _ (P.frame_good a) (P.part_sub run.κ a)
  rw [P.row_off run.k on] at root
  simp only [Panel.lastPart,P.row_off run.k on,view,P.row_off run.h on,
    Frame.prevNonC,Frame.prevBC,Frame.prevAD,Frame.prevA,Frame.prevC,root]
  cases θ
  · exact ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩
  have good := P.frame_good a
  simp only [Panel.readable,ite_true,Frame.good,Frame.root,Frame.relabel,Frame.tint,Frame.ad,
    Frame.bc] at *
  grind only

end Xinghan.Joint
