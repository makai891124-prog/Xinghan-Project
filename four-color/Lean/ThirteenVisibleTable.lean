import ThirteenVisibleLive

/-! 虚边替换为五圈实边，保留表内的交接证据。 -/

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

open Xinghan.Joint.Shore Pulse Surgery Core Bridge Interface Support Linkage Visible

variable {k k' r₀ : Bool} {U W Z T : Face V} {M : V → Prop}


theorem Panel.table_outer (P : Panel G v x l f c) (mini : Surgery.minimum (cut G v) x fs)
    (t₀ : P.tightRows) (o : P.outBC j) (m : P.nearJ j a)
    (ha : Seen fs a) (hz : Seen fs z)
    (off : ¬P.onBit j z) (c₀ : P.start τ z = f (innerInk k r₀))
    (n : (joinedGraph G v x).edge a z) :
    ∃ w, ¬P.onBit j w ∧ (P.frame w).bc ∧ Support.touches fs a w := by
  have bc : (P.frame z).bc := by
    cases k <;> cases r₀
    · exact .inl ⟨τ,c₀⟩
    · exact .inr ⟨τ,c₀⟩
    · exact .inr ⟨τ,c₀⟩
    exact .inl ⟨τ,c₀⟩
  have q₀ := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper τ).2.1
  rcases n with n|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · have ne : mask c a ≠ mask c z := by rw [P.frame_bc.mp bc]; exact m.ad o
    exact ⟨z,off,bc,P.cross_on_table t₀ mini ha hz n ne⟩
  · exact ⟨x q,P.control_off j q,.inl ⟨τ,q₀.read q⟩,
      rim_live P.wheel mini.1 (by simp [border])⟩
  exact (m.ad o (P.frame_bc.mp (.inr ⟨τ,q₀.read s⟩))).elim

theorem Panel.splice.on_table (p : P.splice j τ k r₀ (Seen fs) a b)
    (mini : Surgery.minimum (cut G v) x fs) (t : P.tightRows) (o : P.outBC j) :
    ∃ z, z ≠ a ∧ z ≠ b ∧ P.tableGate j fs z ∧ P.start τ z = f (outerInk r₀) := by
  obtain ⟨z,h,g,m,c₀,⟨u,l₀,_,on,e⟩,w,w₀,col,off,l⟩ := p
  have n : P.nearJ j z := ⟨P.off_outer o c₀,u,on,P.on_real on e⟩
  have ne : mask c z ≠ mask c u := by
    rw [P.frame_bc.mp (o _ on).1]
    exact n.ad o
  exact ⟨z,h,g,⟨n.1,⟨u,on,P.cross_on_table t mini m l₀ (P.on_real on e) ne⟩,
    P.table_outer mini t o n m w₀ off col l⟩,c₀⟩

end Xinghan.Joint
