import ThirteenSupportCap

/-! 由跨组边数取等排除 ps 原本就是实边。只有新面使用该边，故辅助表仍无闭合子表。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}

theorem Panel.no_ps (P : Panel G v x l f c) (t₀ : P.tightRows) :
    ¬(cut G v).edge (x p) (x s) := by
  intro e
  let σ : Bits G v x l c := fun _ => false
  let h := mask (P.start σ)
  have m : mass (joinedGraph G v x) h l = mass (cut G v) h l := by
    apply Reduction.degreeSum_congr (G := Crossing.band (joinedGraph G v x) h) (H := Crossing.band (cut G v) h)
    intro i j _ _
    have := (cut G v).symm e
    simp only [joinedGraph,tie,Crossing.band]
    grind only
  have u := (t₀.2 σ).2.1
  have n := (P.joined_forest t₀ σ).2.2.2.1
  unfold h at m
  omega

theorem Panel.cap_ok (P : Panel G v x l f c) (m : Surface (cut G v).edge x fs) :
    ∀ t ∈ cap x fs, realFace (joinedGraph G v x) t := by
  intro u h
  rcases List.mem_cons.mp h with rfl|q
  · have ne : x s ≠ x p := by
      have n := P.wheel.rim.1
      simp at n
      grind only
    exact ⟨.inl ((cut G v).symm (P.wheel.edge t)),.inl ((cut G v).symm (P.wheel.edge s)),
      .inr ⟨ne,.inr ⟨rfl,rfl⟩⟩⟩
  obtain ⟨a,b,d⟩ := m.1 _ q
  exact ⟨.inl a,.inl b,.inl d⟩

theorem Panel.cap_min (P : Panel G v x l f c) (t₀ : P.tightRows)
    (mini : Surgery.minimum (cut G v) x fs) : minimalFlow (cap x fs) := by
  apply (minimalFlow.of_min mini (rim_clean P.wheel)).front (x s) (x p)
  · have n := P.wheel.rim.1
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil] at n
    have sp : x s ≠ x p := by grind only
    have tp : x t ≠ x p := by grind only
    have ts : x t ≠ x s := by grind only
    simp [flow,sides,total,unitEdge,unitOf,sp,tp,ts,Ne.symm sp]
  exact fun _ h g => P.no_ps t₀ ((cut G v).symm (used_real mini.1.1 h g))
end Xinghan.Joint
