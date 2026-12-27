import ThirteenPulseSigns

/-! 在配对两侧至少各能读到一次 A。此时双负见证的两端中时都必须是 A。 -/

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

theorem StarRun.Coherent.read_a (h : run.Coherent fs u z) : run.hasA z := by
  apply Classical.byContradiction
  intro k
  obtain ⟨n,f₀,p⟩ := h.toSole.no_a_negative h.surf k
  have g := h.other.pp (h.transfer (Int.ne_of_lt f₀) p)
  omega

theorem StarRun.Coherent.mm (h : run.Coherent fs u z) {n : Int}
    (k : run.hitCount fs u z false false n) : n = 0 := by
  obtain ⟨l,r⟩ := hit_values k
  obtain ⟨a,_,p,_,m,_⟩ := h.toSole.first_edge h.surf h.read_a l
  obtain ⟨_,d,_,q,w,_⟩ := h.toSole.last_edge h.surf h.read_a r
  have g := h.toSole.record h.surf h.tight h.missing h.triangles p q k
  apply Classical.byContradiction
  intro e
  have t := (h.toSole.net_triangle h.surf (e ∘ g.symm.trans)).2.2.2
  have link : (run.front a).mid.link (run.front d).mid := t.2.2.2.2.1.1
  exact Frame.apart_a link m w

theorem StarRun.Coherent.count_zero (h : run.Coherent fs u z) {n : Int} {r s : Bool}
    (k : run.hitCount fs u z r s n) : n = 0 := by
  apply Classical.byContradiction
  intro ne
  have q := h.transfer ne k
  cases r <;> cases s
  · exact ne (h.mm k)
  · have := h.mp k
    have := h.other.pm q
    omega
  · have := h.pm k
    have := h.other.mp q
    omega
  have := h.other.mm q
  omega

end Xinghan.Joint
