import ThirteenOrderUnlike

/-! 不用另给必经点。第一帧例外与只能借用接根边的配对等价。 -/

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

open Ordered
variable {i₀ : Bool} {L₀ R₀ : List V}

theorem Panel.split_of_unlike (P : Panel G v x l f c) (e : P.onlyEdge σ τ u z)
    (h : P.unlikeRoot σ u z a) (right : P.outerSpoke σ z A b)
    (q : Walk (joinedGraph G v x).edge (P.offEdge σ u z A C) a b) :
    P.splitEnds σ u z a b := by
  refine ⟨h.1,right,q,?_⟩
  intro w
  have m : P.acWay σ a b := Fixed.stay_inside w fun _ v => v.ends.2.2
  have k : P.acWay σ a z := m.step (.inr right.1) (.inr e.2.1)
  have n : P.acWay σ (x p) a ↔ P.acWay σ (x p) z :=
    ⟨fun t => t.append k,fun t => t.append (Reduction.reverse_walk k)⟩
  exact (iff_not_self (n.symm.trans h.2))

theorem Panel.split_reverse (P : Panel G v x l f c) (e : P.onlyEdge σ τ u z)
    (h : P.splitEnds σ u z a b) : P.splitEnds τ z u b a := by
  have eq : P.offEdge σ u z A C = P.offEdge τ z u A C := by
    funext i
    have k := e.2.2.2.2 i
    unfold offEdge Two
    exact propext (by grind only)
  have t {i} (r : P.start σ i = f A) : P.start τ i = f A := by
    have ui : i ≠ u := by rintro rfl; exact nomatch P.chart.separate (r.symm.trans e.1)
    have zi : i ≠ z := by rintro rfl; exact nomatch P.chart.separate (r.symm.trans e.2.1)
    have w := e.2.2.2.2 i
    grind only
  refine ⟨⟨h.2.1.1,t h.2.1.2⟩,⟨h.1.1,t h.1.2⟩,?_,?_⟩
  · rw [← eq]
    exact Reduction.reverse_walk h.2.2.1
  rw [← eq]
  exact fun w => h.2.2.2 (Reduction.reverse_walk w)

theorem Panel.unlike_unique (P : Panel G v x l f c) (t : P.tightRows)
    (e : (cut G v).edge u z) (k : P.onlyEdge σ τ u z)
    (h : P.unlikeRoot σ u z a) (q : P.unlikeRoot σ u z b) : a = b := by
  have pair : pairs _ _ _ _ := P.last_matching t e k
  obtain ⟨_,m,n,_⟩ := pair.toRight a h.1
  obtain ⟨_,i,r,_⟩ := pair.toRight b q.1
  exact (P.split_one t e k (P.split_of_unlike k q i r) (P.split_of_unlike k h m n)).1

end Xinghan.Joint
