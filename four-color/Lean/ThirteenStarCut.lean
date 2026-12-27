import ThirteenStarAnchor

/-! 对任何给定的 BD 路支集检验同一物理顶点。 -/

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


theorem Panel.rim_no_cross (P : Panel G v x l f c) :
    Kempe.Noncrossing (cut G v).edge (x p) (x q) (x s) (x t) := by
  have a := P.wheel
  have nd : [x p,x q,x r,x s,x t].Nodup := a.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨_,pr,ps,_⟩,⟨_,qs,qt⟩,⟨_,rt⟩,_⟩ := nd
  exact Reduction.five_noncrossing a.planar (a.spoke p) (a.spoke q) (a.spoke r)
    (a.spoke s) (a.spoke t) (a.ring p) (a.ring q) (a.ring r) (a.ring s) (a.ring t)
    pr ps qs qt rt

theorem Panel.bd_walk (P : Panel G v x l f c) (hs : P.live σ) :
    Link (cut G v).edge (P.start σ) (f B) (f D) (x q) (x t) := by
  have way : Link (cut G v).edge (P.start σ) (P.start σ (x q)) (P.start σ (x t))
      (x q) (x t) := (hs.1 0 (by decide)).2.1
  have ch := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1
  rw [show P.start σ (x q) = f B from ch.read q,
    show P.start σ (x t) = f D from ch.read t] at way
  exact way

theorem Panel.ac_bd_disjoint (P : Panel G v x l f c)
    (ac : Two (P.start σ) (f A) (f C) a) (bd : Two (P.start σ) (f B) (f D) a) : False := by
  rcases ac with h|h <;> rcases bd with k|k <;>
    exact nomatch P.chart.separate (h.symm.trans k)

theorem Panel.avoid_bridge (P : Panel G v x l f c)
    {U : V → Prop} (way : P.bdWay σ U)
    (path : Walk (cut G v).edge
      (fun y => y = u ∨ Two (P.start σ) (f A) (f C) y) (x p) (x s)) : U u := by
  apply byContradiction
  intro no
  apply P.rim_no_cross
  refine ⟨_,_,path,way,?_⟩
  rintro y (rfl | ac) ⟨hy,bd⟩
  · exact no hy
  exact P.ac_bd_disjoint ac bd

theorem Panel.roots_apart (P : Panel G v x l f c) (h : P.live σ)
    (left : P.acWay σ (x p) a) (right : P.acWay σ (x s) a) : False :=
  P.rim_no_cross ⟨_,_,Walk.append left (Reduction.reverse_walk right),
    P.bd_walk h,fun _ ht hs => P.ac_bd_disjoint ht hs⟩

def Panel.pivot (P : Panel G v x l f c) (σ : Bits G v x l c) (u : V) :=
  (∃ a b, P.constant_neighbor u a A ∧ P.constant_neighbor u b A ∧
    P.acWay σ (x p) a ∧ P.acWay σ (x s) b) ∧
  Link (cut G v).edge (P.start σ) (f B) (f D) (x q) (x t) ∧
  ∀ U, P.bdWay σ U → U u

theorem Panel.force_pivot (P : Panel G v x l f c) (h : P.live σ)
    (ea : P.constant_neighbor u a A) (eb : P.constant_neighbor u b A)
    (left : P.acWay σ (x p) a) (right : P.acWay σ (x s) b) : P.pivot σ u := by
  refine ⟨⟨_,_,ea,eb,left,right⟩,P.bd_walk h,?_⟩
  intro U way
  apply P.avoid_bridge way
  let T := fun y => y = u ∨ Two (P.start σ) (f A) (f C) y
  have m : Walk (cut G v).edge T (x p) a := Fixed.stay_inside left (fun _ v => .inr v.ends)
  have n : Walk (cut G v).edge T (x s) b := Fixed.stay_inside right (fun _ v => .inr v.ends)
  exact (m.step (.inl ea.1) (.inl rfl)).append
    (Reduction.reverse_walk (n.step (.inl eb.1) (.inl rfl)))

theorem Panel.pivot_group (P : Panel G v x l f c)
    (bad : ¬ DoubleUse G v) (all : P.allCross) (k : P.band j p₀ u) :
    ∃ a b, P.constant_neighbor u a A ∧ P.constant_neighbor u b A ∧
      ∀ σ, σ j = p₀ → P.acWay σ (x p) a ∧ P.acWay σ (x s) b ∧ P.pivot σ u := by
  obtain ⟨a,b,d,e,ea,eb,_,_,read⟩ := k
  refine ⟨a,b,ea,eb,?_⟩
  intro σ eq
  have live := P.all_live_of_bad bad σ
  obtain ⟨ra,rb,_⟩ := read σ eq
  have left := (P.ac_one live (ea.2 σ)).mpr ra
  have right := P.meets_s (σ := σ) all (P.finite.2 _ _ eb.1).1 (.inl (eb.2 σ))
    (fun way => nomatch rb.symm.trans ((P.ac_one live (eb.2 σ)).mp way))
  exact ⟨left,right,P.force_pivot live ea eb left right⟩

end Xinghan.Joint
