import ThirteenCrossBreak

/-! B 端同时接触两个 AC 根区时，有且只有一对不能在原图的两端之外直接连通。 -/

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

def Panel.splitEnds (P : Panel G v x l f c) (σ : Bits G v x l c)
    (u z a b : V) :=
  P.outerSpoke σ u A a ∧ P.outerSpoke σ z A b ∧
  Walk (joinedGraph G v x).edge (P.offEdge σ u z A C) a b ∧
  ¬Walk (cut G v).edge (P.offEdge σ u z A C) a b

theorem Panel.split_one (P : Panel G v x l f c) (t : P.tightRows)
    (e : (cut G v).edge u z) (k : P.onlyEdge σ τ u z)
    (h : P.splitEnds σ u z a b) (g : P.splitEnds σ u z d w) : d = a ∧ w = b :=
  pairs.single_break (P.last_matching t e k) h.1 h.2.1 h.2.2.1 h.2.2.2
    g.1 g.2.1 g.2.2.1 g.2.2.2

theorem Panel.split_real (P : Panel G v x l f c) (h : P.splitEnds σ u z a b) :
    (Walk (cut G v).edge (P.offEdge σ u z A C) a (x p) ∧
      Walk (cut G v).edge (P.offEdge σ u z A C) (x s) b) ∨
    (Walk (cut G v).edge (P.offEdge σ u z A C) a (x s) ∧
      Walk (cut G v).edge (P.offEdge σ u z A C) (x p) b) :=
  (tie_segment h.2.2.1).resolve_left h.2.2.2

theorem Panel.split_has (P : Panel G v x l f c) (t : P.tightRows)
    (e : (cut G v).edge u z) (k : P.onlyEdge σ τ u z)
    (live : P.live σ) (cut₀ : P.pivot σ u) : ∃ a b, P.splitEnds σ u z a b := by
  obtain ⟨g,h,eg,eh,a,b⟩ := cut₀.1
  have pairs := P.last_matching t e k
  have lg : P.outerSpoke σ u A g := ⟨(cut G v).symm eg.1,eg.2 σ⟩
  have lh : P.outerSpoke σ u A h := ⟨(cut G v).symm eh.1,eh.2 σ⟩
  obtain ⟨i,li,o,_⟩ := pairs.toRight g lg
  obtain ⟨j,lj,r,_⟩ := pairs.toRight h lh
  by_cases w : Walk (cut G v).edge (P.offEdge σ u z A C) g i
  · refine ⟨h,j,lh,lj,r,?_⟩
    intro n
    have go {a b : V} (r : P.acWay σ a b) {d : V}
        (walk : Walk (cut G v).edge (P.offEdge σ u z A C) b d)
        (right : P.outerSpoke σ z A d) : P.acWay σ a z :=
      (r.append (Fixed.stay_inside walk fun _ u => u.ends.2.2)).step (.inr right.1) (.inr k.2.1)
    exact P.roots_apart live (go a w li) (go b n lj)
  exact ⟨g,i,lg,li,o,w⟩

theorem Panel.split_exact (P : Panel G v x l f c) (t : P.tightRows)
    (e : (cut G v).edge u z) (k : P.onlyEdge σ τ u z)
    (live : P.live σ) (cut₀ : P.pivot σ u) :
    ∃ a b, P.splitEnds σ u z a b ∧ a ≠ b ∧
      (∀ i j, P.splitEnds σ u z i j → i = a ∧ j = b) ∧
      (∀ i, P.outerSpoke σ u A i → i ≠ a →
        port (cut G v) (P.offEdge σ u z A C) (P.outerSpoke σ z A) i) ∧
      (∀ j, P.outerSpoke σ z A j → j ≠ b →
        port (cut G v) (P.offEdge σ u z A C) (P.outerSpoke σ u A) j) := by
  obtain ⟨a,b,h⟩ := P.split_has t e k live cut₀
  have uniq {i j} (r : P.splitEnds σ u z i j) := P.split_one t e k h r
  have pairs := P.last_matching t e k
  refine ⟨a,b,h,?_,fun _ _ r => uniq r,?_,?_⟩
  · rintro rfl
    exact h.2.2.2 (.start h.2.2.1.ends)
  · intro i mi ne
    obtain ⟨j,mj,p,q⟩ := pairs.toRight i mi
    exact ⟨j,mj,Classical.byContradiction (fun n => ne (uniq (i := i) (j := j) ⟨mi,mj,p,n⟩).1),
      fun u r w => q u r (tie_walk _ _ w)⟩
  intro j mj ne
  obtain ⟨i,mi,p,q⟩ := pairs.toLeft j mj
  refine ⟨i,mi,?_,fun u r w => q u r (tie_walk _ _ w)⟩
  exact Classical.byContradiction fun n => ne
    (uniq (i := i) (j := j) ⟨mi,mj,Reduction.reverse_walk p,fun r => n (Reduction.reverse_walk r)⟩).2

end Xinghan.Joint
