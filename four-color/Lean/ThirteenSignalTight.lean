import ThirteenSignalCount

/-! 十步回返恰占一半时，两类读数交替。这里允许任意多张分组图。 -/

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

open Xinghan.Fixed (Stuck5)
variable {S : List (V → Color)} {d e : V → Color}

theorem Panel.ten_tight (P : Panel G v x l f c) (rim : RimLaw (cut G v).edge x)
    (nd : S.Nodup) (full : Full (cut G v).edge (lanePin x l) c S)
    (eq : 2 * (P.returns10 S).length = S.length) :
    ∀ d, P.legal d → Stuck5 G v x f d ∧ (P.bounces (P.send d) ↔ ¬P.bounces d) := by
  obtain ⟨n,u⟩ := P.return_pack rim nd full
  have perm : (P.returns10 S ++ (P.returns10 S).map P.send).Perm S :=
    subset_perm_of_nodup n (fun {_} h => (u _ h).1)
      (by rw [List.length_append,List.length_map]; omega)
  have all {a} (m : P.legal a) := (u a (perm.mem_iff.mpr ((full _).mpr m))).2
  have run {a} (m : P.legal a) := P.five_legal m (all m)
  intro d ok
  refine ⟨all ok,fun t r => P.blocked_pair rim ok (all ok) (all (run ok))
    (all (run (run ok))) r t,?_⟩
  intro off
  have m := perm.mem_iff.mpr ((full _).mpr (run ok))
  rcases List.mem_append.mp m with t|t
  · exact (P.returns10_mem.mp t).2.2.2
  obtain ⟨a,b,g⟩ := List.mem_map.mp t
  obtain ⟨m,f⟩ := P.returns10_mem.mp b
  have z : P.legal a := (full _).mp m
  have y : a = d := Fixed.back5_inj P.wheel P.finite z.1 (Twin.chart_of_same P.chart z.2)
    f.1 ok.1 (Twin.chart_of_same P.chart ok.2) (all ok) g
  exact (off (y ▸ f.2.2)).elim

theorem Panel.even_visit (P : Panel G v x l f c) (rim : RimLaw (cut G v).edge x)
    (nd : S.Nodup) (full : Full (cut G v).edge (lanePin x l) c S)
    (eq : 2 * (P.returns10 S).length = S.length) (ok : P.legal d) (back : P.bounces d) :
    mask (P.send (P.send d)) = mask d ∧ P.bounces (P.send (P.send d)) ∧
      mask (P.send (P.send (P.send d))) ≠ mask (P.send d) := by
  have h := P.ten_tight rim nd full eq
  have t := h d ok
  have r := h _ (P.five_legal ok t.1)
  have ne : ¬P.bounces (P.send d) := fun b => t.2.mp b back
  exact ⟨back,r.2.mpr ne,ne⟩

end Xinghan.Joint
