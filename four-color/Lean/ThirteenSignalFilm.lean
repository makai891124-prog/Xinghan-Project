import ThirteenSignalPhase

/-! 这里取五步本身的角色记录。第五步的落点可由本段的末状态直接读取。 -/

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

open Fifteen
variable {η ρ : Bits G v x l c'} {s t : Prop}

open Xinghan.Fixed (Stuck5 runHit runRole)

def Panel.stall (P : Panel G v x l f c) (σ : Bits G v x l c) :=
  Stuck5 G v x f (P.start σ)

noncomputable def Panel.film (P : Panel G v x l f c) (σ : Bits G v x l c)
    (a : V) (i : Nat) := runRole G v x f (P.start σ) i a

theorem Panel.film_flow (P : Panel G v x l f c) (h : P.stall σ) (a : V) :
    Fifteen.Flow (P.film σ a) := by
  have z := valid (pin := lanePin x l) P.proper σ
  exact fun i l => Ten.links (Fixed.role5_step P.wheel z.1
    (Twin.chart_of_same P.chart z.2.1) h a i (by omega))

theorem Panel.film_edge (P : Panel G v x l f c) (h : P.stall σ) (e : (cut G v).edge a b) :
    ∀ i, i < 5 → P.film σ a i ≠ P.film σ b i := by
  intro i l₀ eq
  have z := valid (pin := lanePin x l) P.proper σ
  have r := Fixed.role5_spec P.wheel z.1 (Twin.chart_of_same P.chart z.2.1) h i (by omega)
  apply Fixed.run5_good z.1 x f i _ _ e
  rw [← r,← r]
  exact congrArg (Fixed.paletteAt f i) eq

theorem Panel.reach_five15 (P : Panel G v x l f c) (hs : P.stall σ)
    (hit : runHit G v x f (P.start σ) 4 w) :
    Reach (cut G v).edge (P.half σ) (x r) w := by
  have ok := valid (pin := lanePin x l) P.proper σ
  have walk : Walk (cut G v).edge (fun z => z ∈ l ∧ mask (P.half σ) z ≠ (f B).1) (x r) w :=
    (last_support P.wheel P.finite ok.1 (Twin.chart_of_same P.chart ok.2.1) P.pair hs).mp hit
  clear hit
  induction walk with
  | start => exact here _ _ _
  | step path edge on' ih =>
    exact ih.step (.inl ⟨Reduction.undirect edge,
      (Bool.eq_not_of_ne path.ends.2).trans (Bool.eq_not_of_ne on'.2).symm⟩) trivial

theorem Panel.root_five15 (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (hs : P.stall σ) (eq : mask (P.half σ) = mask c')
    {ρ : Bits G v x l c'} (hq : Q.stall ρ) (mu : u ∈ l) :
    (Q.frame u).root ↔ runHit G v x f (P.start σ) 4 u := by
  rw [Q.frame_root_of_five hq mu]
  have back : Reach (cut G v).edge c' (x r) u ↔
      Reach (cut G v).edge (P.half σ) (x r) u := by unfold Reach mono; rw [eq]
  rw [back]
  refine ⟨?_,P.reach_five15 hs⟩
  intro path
  have s₀ := valid (pin := lanePin x l) P.proper σ
  rw [last_support (c := P.start σ) P.wheel P.finite s₀.1 (Twin.chart_of_same P.chart s₀.2.1) P.pair hs]
  have first : (Q.frame (x r)).a := ⟨fun _ => false,
    (Twin.chart_of_same Q.chart (valid (pin := lanePin x l) Q.proper (fun _ => false)).2.1).read r⟩
  have ne : mask (P.half σ) (x r) ≠ (f B).1 := by
    rw [eq]
    exact Q.frame_ad.mp (.inl first)
  have mr := (P.finite.2 _ _ (P.wheel.edge r)).1
  change Walk (cut G v).edge (fun w => w ∈ l ∧ mask (P.half σ) w ≠ (f B).1) (x r) u
  clear mu back
  induction path with
  | start => exact Walk.start ⟨mr,ne⟩
  | step path e _ ih =>
    have edge := e.elim (fun h => h.1) (fun h => (cut G v).symm h.1)
    exact ih.step (.inl edge) ⟨(P.finite.2 _ _ edge).2,fun h =>
      ih.ends.2 ((e.elim (fun t => t.2) (fun t => t.2.symm)).trans h)⟩

end Xinghan.Joint
