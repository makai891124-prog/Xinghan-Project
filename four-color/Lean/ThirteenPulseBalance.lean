import ThirteenPulseValues

/-! C 转根 A 的例外若贴着任一主项，则两次中心对端观测都排除 A。 -/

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

theorem StarRun.Sole.ca_pair (h : run.Sole u z) (e : (cut G v).edge u a)
    (m : (run.front a).atAC ∨ (run.front a).atDB)
    (n : (run.front z).atCA) (p : (cut G v).edge a z) (r : Bits G v x l c') :
    P.history (run.ι r) z 1 = D ∧ P.history (run.ι r) z 7 = B := by
  obtain ⟨s,fst,snd⟩ := h.tape e r
  obtain ⟨t,fst',snd'⟩ := h.tape h.edge r
  rw [run.seven_two]
  exact ViewPair.ca_ticks s t fst snd fst' snd' m n
    (P.hist_ne (P.all_live_of_bad run.bad _) p)
    (Q.hist_ne (Q.all_live_of_bad run.bad _) p)

theorem StarRun.Sole.no_exception (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (k : run.hasA z) (p : flow (linkTable fs u) a b ≠ 0)
    (m : (run.front a).atAC ∨ (run.front a).atDB) : ¬(run.front b).atCA := by
  intro n
  obtain ⟨ua,ab,ub,_⟩ := h.net_triangle surf p
  have eq := h.only_c ub n.1
  subst b
  rcases k with ⟨r,g⟩|⟨r,g⟩
  · exact nomatch (h.ca_pair ua m n ab r).1.symm.trans g
  exact nomatch (h.ca_pair ua m n ab r).2.symm.trans g

theorem StarRun.Sole.balance (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (k : run.hasA z) :
    run.rate fs u atAC atDB = -1 ∧
    run.rate fs u atAC atDA + run.rate fs u atAC atCB = 1 ∧
    run.rate fs u atAA atDB + run.rate fs u atCC atDB = 1 := by
  have l : run.rate fs u atAC atDB + run.rate fs u atAC atDA + run.rate fs u atAC atCB = 0 := by
    apply partition_zero (at_zero surf h.interior _)
    intro a b p m
    exact (ViewPair.gates_at (h.net_triangle surf p).2.2.2 (h.centre (surface_rim surf))
      (h.no_exception surf k p (.inl m))).1 m
  have r : run.rate fs u atDB atAC + run.rate fs u atDB atAA + run.rate fs u atDB atCC = 0 := by
    apply partition_zero (at_zero surf h.interior _)
    intro a b p m
    exact (ViewPair.gates_at (h.net_triangle surf p).2.2.2 (h.centre (surface_rim surf))
      (h.no_exception surf k p (.inr m))).2 m
  have := run.rate_turn fs u atAC atDB
  have := run.rate_turn fs u atAA atDB
  have := run.rate_turn fs u atCC atDB
  have := h.four_rates surf
  omega

end Xinghan.Joint
