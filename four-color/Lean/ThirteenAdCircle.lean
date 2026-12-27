import ThirteenAdTravel

/-! 从重复计数的面表提取至少十个真实顶点。对同一张子圈的十道切口逐一读数。 -/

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


variable {k : K G v x l c} {y : Joined V} {ts : List (Joined V)}

variable {es : List (Edge V)} {xs : List (List (Edge V))}

noncomputable def Panel.dial (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  liftTen (fun u => (Q.frame u).fifth) P.markB

noncomputable def Panel.cuts (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  cutTen Q.pulse (fun u => (Q.frame u).fifth) P.markB

structure Panel.LongTurn (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j k : K G v x l c) (fs : List (Face V)) (es : List (Edge V)) : Prop where
  simple : SimpleIn (P.openWord Q j k fs) es
  sites : ∀ u ∈ es.map Prod.fst, P.onBit k u
  positive : 0 < lineSum Q.pulse es
  even : 2 ∣ lineSum Q.pulse es
  short : 5 * lineSum Q.pulse es ≤ es.length
  long : 10 ≤ es.length
  equal : ∀ r : Int, 2 * lineSum (P.cuts Q r) es = lineSum Q.pulse es
  hit : ∀ r : Int, ∃ u z, (u,z) ∈ es ∧ P.openWord Q j k fs u z ∧
    (P.dial Q u - r) % 10 = 0 ∧ (P.dial Q z - r - 1) % 10 = 0 ∧
    5 * Q.pulse u z + (Q.frame z).fifth - (Q.frame u).fifth = 1

variable (run : AdRun P Q j p₀ q₀)


include run

theorem AdRun.long (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (s : SimpleIn (P.wordStep j k fs) es) (p : 0 < lineSum Q.pulse es) :
    P.LongTurn Q j k fs es := by
  obtain ⟨a,t,n,y⟩ := s
  obtain ⟨z,u⟩ := run.open_walk wall surf t
  have w := u (fun h => (Int.ne_of_gt p) (z h))
  have l := run.lift wall surf
  have e := l.sum w
  have bound := l.bound w
  refine ⟨⟨a,w,n,y⟩,?_,p,⟨lineSum (edgeTurn Q.pulse (fun u => (Q.frame u).fifth) P.markB) es,?_⟩,by omega,by omega,l.cut_law w,l.hit w p⟩
  · exact t.starts (fun _ _ h => (P.word_sites surf h).1)
  omega

theorem AdRun.hot_circle (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (h : SplitInto (P.wordStep j k fs) (P.word j k fs) xs) :
    ∃ es ∈ xs, P.LongTurn Q j k fs es := by
  obtain ⟨ts,m,t,p⟩ := h.some_hot (W := Q.pulse) (by rw [run.word_sum surf wall]; decide)
  exact ⟨ts,m,run.long wall surf t p⟩

end Xinghan.Joint
