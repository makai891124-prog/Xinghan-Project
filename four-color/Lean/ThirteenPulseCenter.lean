import ThirteenPulseOuter

/-! 全部非零面都接触同一个 B 中心。 -/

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

theorem StarRun.Sole.centre (h : run.Sole u z) (rim : RimLaw (cut G v).edge x) :
    (run.front u).contact :=
  ⟨h.left.2.1,(h.lock rim).1⟩

theorem StarRun.Sole.cyan (h : run.Sole u z) : (run.front z).now.lc := by
  rcases P.row_marked run.cut_pair h.right.1 with b|c
  · exact False.elim (run.blue_exclusive ⟨h.right.1,b.1⟩ h.right)
  exact c.1

theorem StarRun.Sole.only_blue (h : run.Sole u z) (k : P.ended Q j run.ι a b d) :
    d = u := by
  apply ((h.only d).mp k.2).resolve_right
  intro eq
  subst d
  exact h.cyan.2 k.1.1.1

theorem StarRun.Sole.one_sink (h : run.Sole u z) (k : P.sink Q j run.ι a b d) :
    a = u ∨ b = u ∨ d = u := by
  rcases k with g|g|g
  · exact .inr (.inr (h.only_blue g))
  · exact .inl (h.only_blue g)
  · exact .inr (.inl (h.only_blue g))

theorem StarRun.Sole.remote (h : run.Sole u z)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (p : a ≠ u) (q : b ≠ u) (r : d ≠ u) : P.spin Q j run.ι a b d = 0 := by
  rcases P.spin_law Q run.bad run.go run.cut_pair ab bd da with k|k|k
  · exact k
  · have := h.one_sink k.2
    grind only
  have := h.one_sink k.2
  grind only

theorem StarRun.Sole.corner (h : run.Sole u z)
    (ua : (cut G v).edge u a) (ab : (cut G v).edge a b) (bu : (cut G v).edge b u) :
    (run.front a).patch (run.front b) (run.front u) ∧
    P.spin Q j run.ι a b u = (run.front a).curl (run.front b) (run.front u) := by
  have m : P.touches j (a,b,u) := .inr (.inr h.left.1)
  obtain ⟨l,r,n⟩ := P.star_near run.cut_pair.1 ab bu ua m
  refine ⟨(P.six_patch Q run.bad run.go run.cut_pair ab bu ua m).1,?_⟩
  rw [Panel.spin,P.chord_near Q run.cut_pair l r,P.chord_near Q run.cut_pair r n,
    P.chord_near Q run.cut_pair n l]
  rfl

end Xinghan.Joint
