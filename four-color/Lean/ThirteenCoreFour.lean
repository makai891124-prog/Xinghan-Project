import ThirteenCoreFixed

/-! 两个分组给出不同回应时，沿第二个分组再走一步，得到第四条真实对边。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core

variable {k k' : Bool} {U W Z T : Face V}

theorem Panel.moves.four (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows)
    (out : P.outBC j) (h : P.moves j fs U) (σ : Bits G v x l c) (k : Bool) :
    ∃ W Z T τ k', P.mates j fs σ k U W ∧ P.mates j fs τ k' U Z ∧
      P.mates j fs τ k' W T ∧ [U,W,Z,T].Nodup ∧ ∀ i ∈ [U,W,Z,T], P.moves j fs i := by
  obtain ⟨W,g⟩ := h.1.has_mate mini t out σ k
  have neg : ¬ ∀ τ k', P.mates j fs τ k' U W := fun p => h.2 ⟨W,p⟩
  simp only [not_forall] at neg
  obtain ⟨τ,k',n⟩ := neg
  obtain ⟨Z,b⟩ := h.1.has_mate mini t out τ k'
  obtain ⟨T,a⟩ := g.2.1.has_mate mini t out τ k'
  have wz : W ≠ Z := fun e => n (e.symm ▸ b)
  have ut : U ≠ T := fun e => n (e.symm ▸ Panel.mates.swap mini.1 a)
  have zt : Z ≠ T := by
    intro e
    subst T
    exact g.diff ((Panel.mates.swap mini.1 b).unique mini t out (Panel.mates.swap mini.1 a))
  have r := g.pass mini t out h
  have l := b.pass mini t out h
  have p := a.pass mini t out r
  refine ⟨W,Z,T,τ,k',g,b,a,by simp [g.diff,b.diff,a.diff,wz,ut,zt],?_⟩
  intro i m
  simp only [List.mem_cons,List.not_mem_nil] at m
  grind only

theorem Panel.moves.four_edges (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows)
    (out : P.outBC j) (h : P.moves j fs U) :
    ∃ s : List (Face V), U ∈ s ∧ s.length = 4 ∧ s.Nodup ∧
      (∀ i ∈ s, P.moves j fs i) ∧
      (∀ i ∈ s, ∀ r ∈ s, i ≠ r → i.2 ≠ r.2 ∧ i.2 ≠ r.2.swap) := by
  obtain ⟨W,Z,T,_,_,_,_,_,nd,all⟩ := h.four mini t out (fun _ => false) false
  exact ⟨[U,W,Z,T],List.mem_cons_self,rfl,nd,all,fun _ m _ n =>
    (all _ m).different mini (all _ n).1⟩
end Xinghan.Joint
