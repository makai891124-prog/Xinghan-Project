import ThirteenHexagonFew

/-! 把通量的六步闭合定理用于任意一行的两种颜色。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible Hexagon

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.trace_balanced (P : Panel G v x l f c) (j : K G v x l c)
    (m : Surface (cut G v).edge x fs) : balanced (Interface.trace fs (P.onBit j)) :=
  fun _ => at_source m (P.control_off j) _

theorem Panel.current.colored (mini : Surgery.minimum (cut G v) x fs) (o : P.outBC j)
    (σ : Bits G v x l c) (k : Bool) (g : P.current j fs a b ≠ 0) :
    P.axis σ k a ≠ P.axis σ k b := by
  obtain ⟨e,h,l₁⟩ := Panel.current.near mini o g
  have p := h.1.outer o σ k
  have r := l₁.1.outer o σ k
  intro n
  rw [n] at p
  exact (valid (pin := lanePin x l) P.proper σ).1 _ _ e (p.trans r.symm)

theorem Panel.activeSix.net (h : P.activeSix j fs σ) (k : Bool)
    (mini : Surgery.minimum (cut G v) x fs) (o : P.outBC j)
    (b : Hexagon.small (Interface.trace fs (P.onBit j))) :
    Hexagon.six (Interface.trace fs (P.onBit j)) (P.axis σ k) := by
  refine ⟨b,P.trace_balanced _ mini.1,fun _ _ p => (trace_one P.wheel mini p).1,
    fun _ _ => Panel.current.colored mini o σ k,?_⟩
  intro i
  have s : P.threeOf j fs σ (outerInk i) := by cases i; exact h.1; exact h.2
  obtain ⟨a,b,c,n,p⟩ := s
  exact ⟨[a,b,c],rfl,n,fun z m => ⟨(p z m).1,P.axis_outer σ k i (p z m).2⟩⟩

theorem Panel.moves.ring (h : P.moves j fs U)
    (mini : Surgery.minimum (cut G v) x fs) (fill : TriangleSpan (cut G v).edge)
    (t : P.tightRows) (o : P.outBC j)
    (b : Hexagon.small (Interface.trace fs (P.onBit j)) ∨
      Hexagon.few (Interface.trace fs (P.onBit j))) :
    ∃ c d e r, [U.2.1,U.2.2,c,d,e,r].Nodup ∧
      ∀ a b, 0 < P.current j fs a b ↔ (a,b) ∈ Hexagon.order U.2.1 U.2.2 c d e r := by
  have s := b.elim id (Hexagon.few.small_bound (P.trace_balanced _ mini.1))
  have q := (h.active_three mini fill t o (fun _ => false)).six mini o
  exact (q.net false mini o s).complete (h.live_edge mini)

end Xinghan.Joint
