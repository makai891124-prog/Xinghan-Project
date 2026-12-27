import ThirteenPulseExclude

/-! 定位两个方向的实际接触点。从分量的任意两个不同顶点走向第三点。 -/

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


open Crossing Ordered Xinghan.Joint.Stream
variable {S : List (V → Color)}

variable {i₀ : Bool} {L₀ R₀ : List V}

variable {δ : Bits G v x l c} {η : Bits G v x l c'} {ξ : Bits G v x l c''}
variable {run : StarRun P Q R j p₀ q₀}

open Pulse

open ViewPair (atAC atDB atAA atDA atCB atCC atCA)

def StarRun.beating (run : StarRun P Q R j p₀ q₀) (u : V) :=
  run.blue u ∧ (Q.frame u).rootD ∧ ∀ η, P.beat (run.ι η) u

theorem StarRun.locate_beat (run : StarRun P Q R j p₀ q₀)
    (rim : RimLaw (cut G v).edge x) : ∃ u, run.beating u := by
  obtain ⟨a,b,u,ab,bu,ua,e⟩ := P.locate_contact Q run.bad run.go run.cut_pair rim
  have m := e.1.1
  have read := P.ended_trace Q run.bad run.go run.cut_pair ab bu ua e
  have blue := (P.row_marked run.cut_pair e.2).elim
    (fun k => k.1) (fun k => (k.1.2 m.1).elim)
  exact ⟨u,⟨e.2,blue⟩,m.2,fun η => (read η).1⟩

theorem Panel.bit_escape (P : Panel G v x l f c) (on : P.onBit j u) (f₀ : P.onBit j z)
    {A₀ : V → Prop} (m : A₀ u) (n : ¬A₀ z) :
    ∃ i d, A₀ i ∧ ¬A₀ d ∧ P.onBit j i ∧ P.onBit j d ∧ (cut G v).edge i d := by
  have aux {y} (p : Reach (cut G v).edge c u y) :
      A₀ y ∨ ∃ i d, A₀ i ∧ ¬A₀ d ∧ P.onBit j i ∧ P.onBit j d ∧ (cut G v).edge i d := by
    induction p with
    | start => exact .inl m
    | @step a b q e w ih =>
      by_cases k : A₀ b
      · exact .inl k
      rcases ih with h|h
      · exact .inr ⟨a,b,h,k,(tag_eq _ q).symm.trans on,(tag_eq _ (q.step e w)).symm.trans on,
          e.elim (fun g => g.1) (fun g => (cut G v).symm g.1)⟩
      exact .inr h
  exact (aux (P.on_path on f₀)).resolve_left n

include run in
theorem StarRun.find_third (surf : Surface (cut G v).edge x fs) (t : P.tightRows)
    (lost : P.bothLost) (fill : TriangleSpan (cut G v).edge)
    (p : P.onBit j u) (q : P.onBit j z) (ne : u ≠ z) :
    ∃ a, P.onBit j a ∧ a ≠ u ∧ a ≠ z ∧ ((cut G v).edge u a ∨ (cut G v).edge z a) := by
  have w : ∃ a, P.onBit j a ∧ ¬(a = u ∨ a = z) := by
    apply Classical.byContradiction
    intro k
    apply run.no_pair surf t lost fill ne
    intro y
    exact ⟨fun g => Classical.byContradiction fun no => k ⟨_,g,no⟩,
      fun h => h.elim (fun e => e.symm ▸ p) (fun e => e.symm ▸ q)⟩
  obtain ⟨a,y,n⟩ := w
  obtain ⟨i,d,m,b,_,on,e⟩ := P.bit_escape (A₀ := fun a => a = u ∨ a = z) p y (.inl rfl) n
  refine ⟨d,on,fun k => b (.inl k),fun k => b (.inr k),?_⟩
  rcases m with rfl|rfl
  · exact .inl e
  exact .inr e

end Xinghan.Joint
