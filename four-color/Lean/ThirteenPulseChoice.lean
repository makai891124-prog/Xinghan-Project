import ThirteenPulseMinus

/-! 能读到 A 时，从守恒式选出同一批中的稳定邻边。 -/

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

theorem StarRun.Sole.main_edge (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (k : run.hasA z) :
    ∃ a d, run.steadyFirst u a true ∧ run.steadyLast u d true ∧
      flow (linkTable fs u) a d < 0 := by
  have p : run.rate fs u atAC atDB < 0 := by rw [(h.balance surf k).1]; decide
  obtain ⟨a,d,m,n,e⟩ := take_neg p
  obtain ⟨ua,_,ud,_⟩ := h.net_triangle surf (Int.ne_of_lt e)
  exact ⟨a,d,h.ac_end ua m,h.db_end ud n,e⟩

theorem StarRun.Sole.first_edge (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (k : run.hasA z) (w : run.firstAt z false) :
    ∃ a d, run.steadyFirst u a false ∧ run.steadyLast u d true ∧
      (run.front a).mid.rootA ∧ 0 < flow (linkTable fs u) a d := by
  have g := (h.balance surf k).2.2
  have t := h.no_cc surf w
  obtain ⟨a,d,m,n,e⟩ := take_pos (show 0 < run.rate fs u atAA atDB by omega)
  obtain ⟨_,_,ud,_⟩ := h.net_triangle surf (Int.ne_of_gt e)
  exact ⟨a,d,h.aa_end surf (Int.ne_of_gt e) m n,h.db_end ud n,m.2,e⟩

theorem StarRun.Sole.last_edge (h : run.Sole u z) (surf : Surface (cut G v).edge x fs)
    (k : run.hasA z) (w : run.lastAt z false) :
    ∃ a d, run.steadyFirst u a true ∧ run.steadyLast u d false ∧
      (run.front d).mid.rootA ∧ 0 < flow (linkTable fs u) a d := by
  have g := (h.balance surf k).2.1
  have t := h.no_cb surf w
  obtain ⟨a,d,m,n,e⟩ := take_pos (show 0 < run.rate fs u atAC atDA by omega)
  obtain ⟨ua,_,_,_⟩ := h.net_triangle surf (Int.ne_of_gt e)
  exact ⟨a,d,h.ac_end ua m,h.da_end surf (Int.ne_of_gt e) m n,n.2,e⟩

end Xinghan.Joint
