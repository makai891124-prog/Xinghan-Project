import ThirteenLinkageConnected

/-! 原五圈的 AB 与 DC 各占连续一段。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.along_rim (P : Panel G v x l f c) (σ : Bits G v x l c) (i : Bool) :
    along x (P.lane σ false i) := by
  have h := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1
  have p₀ := P.axis_outer σ false false (a := x p) (h.read p)
  have q₀ := P.axis_inner σ false false (a := x q) (h.read q)
  have r₀ := P.axis_outer σ false false (a := x r) (h.read r)
  have s₀ := P.axis_inner σ false true (a := x s) (h.read s)
  have t₀ := P.axis_outer σ false true (a := x t) (h.read t)
  have pq : outer x (x p) (x q) := .inl (by simp [border])
  have qr : outer x (x q) (x r) := .inl (by simp [border])
  have st : outer x (x s) (x t) := .inl (by simp [border])
  refine ⟨if i then x s else x q,?_⟩
  intro a b m g
  have e : a = x p ∨ a = x q ∨ a = x r ∨ a = x s ∨ a = x t := by
    simp only [outer,border,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at g
    grind only
  unfold lane at m ⊢
  cases i
  · rcases (show a = x p ∨ a = x q ∨ a = x r by grind only) with rfl|rfl|rfl
    · exact .step (.start m) (.inl pq) q₀
    · exact .start m
    exact .step (.start m) (.inr qr) q₀
  rcases (show a = x s ∨ a = x t by grind only) with rfl|rfl
  · exact .start m
  exact .step (.start m) (.inr st) s₀

theorem Panel.support_links (P : Panel G v x l f c) (t : P.tightRows)
    (mini : Surgery.minimum (cut G v) x fs) :
    ConnectedLinks (Support.touches fs) fs := by
  let σ : Bits G v x l c := fun _ => false
  intro z K n m
  let i := P.axis σ false z
  have h := (t.2 σ).2.2.2
  have ok := (valid (pin := lanePin x l) P.proper σ).1
  have a : forest (cut G v) (P.lane σ false i) :=
    forest.of_layer h ok (P.layer_shift false i) fun x s => (P.axis_read σ false i x).mp s
  have b : forest (cut G v) (fun x => ¬P.lane σ false i x) :=
    forest.of_layer h ok (P.layer_shift false (!i)) fun x s =>
      (P.axis_read σ false (!i) x).mp (Bool.eq_not_of_ne s)
  exact active_link P.wheel mini a b (P.along_rim σ i) rfl n m

end Xinghan.Joint
