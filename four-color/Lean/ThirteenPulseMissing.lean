import ThirteenPulseBalance

/-! 对端的固定中时读数若与某一负号见证不合，相应通量整项为零。 -/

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

theorem StarRun.zero_rate {U : ViewPair → Prop} (W : ViewPair → Prop)
    (n : ∀ a b, flow (linkTable fs u) a b ≠ 0 → ¬U (run.front a)) :
    run.rate fs u U W = 0 := by
  have z₀ : skew (fun (_ _ : V) => (0 : Int)) := by intro i j; rfl
  apply Eq.trans _ (total_zero (linkTable fs u))
  apply on_net (turn _ _) z₀
  intro a b e
  have f₀ := n b a (by rw [flow_skew]; omega)
  simp [between,n a b e,f₀]

theorem StarRun.Sole.no_cc (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (k : run.firstAt z false) : run.rate fs u atCC atDB = 0 := by
  obtain ⟨η,q⟩ := k
  have n (a b : V) (e : flow (linkTable fs u) a b ≠ 0) : ¬(run.front a).atCC := by
    intro d
    have p := h.only_c (h.net_triangle surf e).1 d.1
    subst a
    obtain ⟨r,t,_⟩ := h.tape h.edge η
    exact nomatch (ViewPair.ac_one r t (.inr d)).symm.trans q
  exact zero_rate _ n

theorem StarRun.Sole.no_cb (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (k : run.lastAt z false) : run.rate fs u atAC atCB = 0 := by
  obtain ⟨η,q⟩ := k
  rw [run.seven_two] at q
  have n (a b : V) (e : flow (linkTable fs u) a b ≠ 0) : ¬(run.front a).atCB := by
    intro d
    have p := h.only_c (h.net_triangle surf e).1 d.1
    subst a
    obtain ⟨r,_,t⟩ := h.tape h.edge η
    exact nomatch (ViewPair.db_two r t (.inr d)).symm.trans q
  have := run.rate_turn fs u atAC atCB
  have v₀ := zero_rate (run := run) atAC (U := atCB) n
  omega

theorem StarRun.Sole.no_a_rates (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (k : ¬run.hasA z) : 0 < run.rate fs u atAA atDB ∨ 0 < run.rate fs u atAC atDA := by
  have g := h.four_rates surf
  let η : Bits G v x l c' := fun _ => false
  have := h.no_cb surf ⟨η,h.last_else (surface_rim surf) (fun n => k (.inr n)) η⟩
  have := h.no_cc surf ⟨η,h.first_else (fun n => k (.inl n)) η⟩
  omega

end Xinghan.Joint
