import ThirteenCrossFour

/-! 在 AC 两根间只添一条辅助边，四层的跨组边数又一次恰好取等。 -/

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


open Crossing
variable {S : List (V → Color)}

abbrev joinedGraph (G : Graph V) (v : V) (x : Seat → V) :=
  tie (cut G v) (x p) (x s)

theorem Panel.joined_forest (P : Panel G v x l f c) (t : P.tightRows)
    (σ : Bits G v x l c) :
    four_roots (joinedGraph G v x) l x f (P.start σ) ∧
    Reduction.Supports (joinedGraph G v x) l ∧
    Boundary.Proper (joinedGraph G v x).edge (P.start σ) ∧
    mass (joinedGraph G v x) (mask (P.start σ)) l + 8 = 4 * l.length ∧
    noBypass (joinedGraph G v x) (P.start σ) := by
  have ok := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart ok.2.1
  have k := has_palette P.chart P.pair
  have p₀ : P.start σ (x p) = f A := ch.read p
  have s₀ : P.start σ (x s) = f C := ch.read s
  have d : mask (P.start σ) (x p) ≠ mask (P.start σ) (x s) := by
    rw [mask,mask,p₀,s₀,←P.pair]
    exact k.apart
  have member (i) := (P.finite.2 _ _ (P.wheel.edge i)).1
  have hs := tie_support P.finite (member p) (member s)
  have g := tie_proper ok.1 (fun h => d (congrArg Prod.fst h))
  have r := tie_roots ch (t.2 σ).1
  have n := tie_upper P.finite (member p) (member s) d
  have a := (t.2 σ).2.1
  have low := four_lower P.wheel P.finite hs g ch P.pair r
  have upper : mass (joinedGraph G v x) (mask (P.start σ)) l + 8 ≤ 4 * l.length := by
    unfold joinedGraph
    omega
  exact ⟨r,hs,g,Nat.le_antisymm upper low,four_no_detour P.wheel P.finite hs g ch P.pair r upper⟩

theorem Panel.no_extra_spoke (P : Panel G v x l f c) (k : P.onlyEdge σ τ u z)
    (ξ : Bits G v x l c) (M : Ink) :
    spokeAt (joinedGraph G v x) (P.start ξ) (f M) u = P.outerSpoke ξ u M := by
  have p' : u ≠ x p := by
    rintro rfl
    have g : P.start σ (x p) = f A :=
      (Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1).read p
    exact nomatch P.chart.separate (k.1.symm.trans g)
  have s' : u ≠ x s := by
    rintro rfl
    have g : P.start σ (x s) = f C :=
      (Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1).read s
    exact nomatch P.chart.separate (k.1.symm.trans g)
  funext a
  simp [outerSpoke,spokeAt,joinedGraph,tie,p',s']

end Xinghan.Joint
