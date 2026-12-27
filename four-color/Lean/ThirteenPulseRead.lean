import ThirteenPulseCenter

/-! 全图的面环量等于单一中心的完整邻边表之和。 -/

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

theorem StarRun.Sole.read_face (h : run.Sole u z)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    P.spin Q j run.ι a b d = Stream.total (around u (a,b,d))
      (fun i k => (run.front i).curl (run.front k) (run.front u)) := by
  have x : a ≠ b := fun t => (cut G v).irr _ (t ▸ ab)
  have y : b ≠ d := fun t => (cut G v).irr _ (t ▸ bd)
  have z : d ≠ a := fun t => (cut G v).irr _ (t ▸ da)
  simp only [around,total_append,trace_sum]
  by_cases p : a = u
  · subst a
    simp only [ite_true,ite_eq_right (Ne.symm x),ite_eq_right z]
    rw [←(h.corner ab bd da).2]
    unfold Panel.spin
    omega
  by_cases q : b = u
  · subst b
    simp only [ite_true,ite_eq_right p,ite_eq_right (Ne.symm y)]
    rw [←(h.corner bd da ab).2]
    unfold Panel.spin
    omega
  by_cases r : d = u
  · subst d
    simp only [ite_true,ite_eq_right p,ite_eq_right q,Int.zero_add]
    exact (h.corner da ab bd).2
  simp [p,q,r,h.remote ab bd da p q r]

theorem StarRun.Sole.local_two (h : run.Sole u z) (surf : Surface (cut G v).edge x fs) :
    Stream.total (linkTable fs u)
      (fun i k => (run.front i).curl (run.front k) (run.front u)) = 2 := by
  rw [←P.total_spin Q j run.ι run.bad surf]
  have sub (s : List (Face V)) (m : ∀ t ∈ s, t ∈ fs) :
      Stream.total (linkTable s u) (fun i k => (run.front i).curl (run.front k) (run.front u)) =
        (s.map (P.faceSpin Q j run.ι)).sum := by
    induction s with
    | nil => rfl
    | cons t l ih =>
      obtain ⟨a,b,d⟩ := t
      have k : CyclicFace fs a b d := .inl (m _ List.mem_cons_self)
      obtain ⟨ab,bd,da⟩ := edges_of_cyclic surf k
      rw [table_cons,total_append,List.map_cons,List.sum_cons,ih
        (fun t p => m t (List.mem_cons_of_mem _ p)),←h.read_face ab bd da]
      rfl
  exact sub fs (fun _ m => m)

end Xinghan.Joint
