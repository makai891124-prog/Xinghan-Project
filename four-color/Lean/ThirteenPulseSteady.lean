import ThirteenPulseApart

/-! 与对端取相同读数的候选。先固定端点，再取任意见证行。 -/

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

open ViewPair (atAC atDB atAA atDA atCB atCC atCA)

def StarRun.steadyFirst (run : StarRun P Q R j p₀ q₀) (u a : V) (r : Bool) :=
  P.constant_neighbor u a A ∧ ∀ η, P.history (run.ι η) a 1 = oneColor r

def StarRun.steadyLast (run : StarRun P Q R j p₀ q₀) (u d : V) (s : Bool) :=
  P.constant_neighbor u d D ∧ ∀ η, P.history (run.ι η) d 7 = lastColor s

theorem StarRun.Sole.ac_end (h : run.Sole u z) (e : (cut G v).edge u a)
    (m : (run.front a).atAC) : run.steadyFirst u a true := by
  refine ⟨h.const_a e m.1,fun η => ?_⟩
  obtain ⟨a₀,p,_⟩ := h.tape e η
  exact ViewPair.ac_one a₀ p (.inl m)

theorem StarRun.Sole.db_end (h : run.Sole u z) (e : (cut G v).edge u a)
    (m : (run.front a).atDB) : run.steadyLast u a true := by
  refine ⟨h.const_d e m.1,fun η => ?_⟩
  obtain ⟨a₀,_,q⟩ := h.tape e η
  rw [run.seven_two]
  exact ViewPair.db_two a₀ q (.inl m)

theorem StarRun.Sole.aa_end (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (f₀ : flow (linkTable fs u) a b ≠ 0)
    (m : (run.front a).atAA) (n : (run.front b).atDB) : run.steadyFirst u a false := by
  obtain ⟨ua,ab,ub,_⟩ := h.net_triangle surf f₀
  refine ⟨h.const_a ua m.1,fun η => ?_⟩
  obtain ⟨a₀,p,_⟩ := h.tape ua η
  obtain ⟨b₀,q,_⟩ := h.tape ub η
  exact ViewPair.aa_read a₀ b₀ m.1 m.2 (.inl n) p q
    (P.hist_ne (P.all_live_of_bad run.bad _) ab)

theorem StarRun.Sole.da_end (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (f₀ : flow (linkTable fs u) a b ≠ 0)
    (m : (run.front a).atAC) (n : (run.front b).atDA) : run.steadyLast u b false := by
  obtain ⟨ua,ab,ub,_⟩ := h.net_triangle surf f₀
  refine ⟨h.const_d ub n.1,fun η => ?_⟩
  obtain ⟨a₀,_,p⟩ := h.tape ua η
  obtain ⟨b₀,_,q⟩ := h.tape ub η
  rw [run.seven_two]
  exact ViewPair.da_read a₀ b₀ n.1 n.2 (.inl m) p q
    (Q.hist_ne (Q.all_live_of_bad run.bad _) ab)

end Xinghan.Joint
