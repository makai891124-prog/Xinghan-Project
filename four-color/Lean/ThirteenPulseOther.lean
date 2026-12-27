import ThirteenPulseUnique

/-! 两次均无 A 时，固定端点与对端已经同读，余边不能碰到该对端。 -/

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

theorem StarRun.Sole.dc_hit (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (k : ¬run.hasA z) (e : flow (linkTable fs u) a d ≠ 0)
    (m : (run.front a).atAA) (r : run.steadyFirst u a false)
    (n : ¬(run.front d).atDB) : run.lastHit u z d false := by
  obtain ⟨ua,ad,ud,t⟩ := h.net_triangle surf e
  have no : ¬(run.front d).now.lc := by
    intro v₀
    obtain rfl := h.only_c ud v₀
    let i : Bits G v x l c' := fun _ => false
    exact P.hist_ne (P.all_live_of_bad run.bad (run.ι i)) ad 1
      ((r.2 i).trans (h.first_else (fun p => k (.inl p)) i).symm)
  obtain ⟨ld,c₀⟩ := ViewPair.at_dc t (h.centre (surface_rim surf)) m no n
  obtain ⟨η,x₀⟩ := run.mid_c c₀
  obtain ⟨g,_,q⟩ := h.tape ua η
  obtain ⟨i,_,s⟩ := h.tape ud η
  refine ⟨h.const_d ud ld,η,?_,h.last_else (surface_rim surf) (fun p => k (.inr p)) η⟩
  rw [run.seven_two]
  exact ViewPair.dc_two g i q s m ld x₀ (Q.hist_ne (Q.all_live_of_bad run.bad _) ad)

theorem StarRun.Sole.ab_hit (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (k : ¬run.hasA z) (e : flow (linkTable fs u) d a ≠ 0)
    (m : (run.front d).atDA) (r : run.steadyLast u d false)
    (n : ¬(run.front a).atAC) : run.firstHit u z a false := by
  obtain ⟨ud,da,ua,t⟩ := h.net_triangle surf e
  have no : ¬(run.front a).now.lc := by
    intro v₀
    obtain rfl := h.only_c ua v₀
    let i : Bits G v x l c' := fun _ => false
    exact P.hist_ne (P.all_live_of_bad run.bad (run.ι i)) da 7
      ((r.2 i).trans (h.last_else (surface_rim surf) (fun p => k (.inr p)) i).symm)
  obtain ⟨la,b₀⟩ := ViewPair.at_ab t (h.centre (surface_rim surf)) m no n
  obtain ⟨η,x₀⟩ := run.mid_b (P.finite.2 _ _ ua).2 b₀
  obtain ⟨g,q,_⟩ := h.tape ud η
  obtain ⟨i,s,_⟩ := h.tape ua η
  refine ⟨h.const_a ua la,η,?_,h.first_else (fun p => k (.inl p)) η⟩
  exact ViewPair.ab_one g i q s m la x₀ (P.hist_ne (P.all_live_of_bad run.bad _) da)

end Xinghan.Joint
