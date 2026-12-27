import ThirteenAdAnchor

/-! 两侧第三点共用同一条边。非零时一端在控制位，另一端钉在边界。 -/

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


variable {ts : List (Joined V)} {y : Joined V}

def Joined.flip (w : Joined V) : Joined V := ⟨w.dst,w.src,w.right,w.left⟩

def Panel.hinge (P : Panel G v x l f c) (j : K G v x l c) (y : Joined V) :=
  P.onBit j y.left ∧ (P.frame y.right).anchoredAD

def Panel.hingeAt (P : Panel G v x l f c) (j : K G v x l c) (y : Joined V) :=
  P.hinge j y ∨ P.hinge j y.flip

def Panel.bridgePair (P : Panel G v x l f c) (j : K G v x l c)
    (fs : List (Face V)) (y : Joined V) :=
  CyclicFace fs y.src y.dst y.left ∧ CyclicFace fs y.dst y.src y.right ∧
  P.loosePair y.src y.dst ∧ P.hinge j y

theorem Panel.bridge_side (P : Panel G v x l f c) (rel : P.adSign j p₀ q₀)
    (surf : Surface (cut G v).edge x fs) (m : P.bridgePair j fs y) :
    (p₀ = q₀ ↔ P.rSide y.src) ∧ (p₀ = q₀ ↔ P.rSide y.dst) ∧ (p₀ = q₀ ↔ P.rSide y.right) := by
  obtain ⟨_,_,h⟩ := edges_of_cyclic surf m.1
  have same := (P.frame_link h).2.2 (.inl (rel _ m.2.2.2.1).1) (.inr m.2.2.1.1)
  have src := (rel _ m.2.2.2.1).2.trans same
  exact ⟨src,src.trans (P.loose_side (edges_of_cyclic surf m.1).1 m.2.2.1),
    src.trans (P.anchor_link m.2.2.2.2 (edges_of_cyclic surf m.2.1).2.1 m.2.2.1.1)⟩

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.paid_flip (y : Joined V) : run.paid y.flip = run.paid y := by
  exact Int.add_comm _ _

theorem AdRun.paid_bound (surf : Surface (cut G v).edge x fs)
    (matchUp : P.pairedTurns fs ts) (m : y ∈ ts) :
    -1 ≤ run.paid y ∧ run.paid y ≤ 1 := by
  have b := run.jump_bound (edges_of_cyclic surf (P.paired_mem matchUp m).1).1
  have s := run.jump_skew y.src y.dst
  simp only [paid,signedOpposite]
  split <;> split <;> omega

theorem AdRun.bridge (surf : Surface (cut G v).edge x fs)
    (h : CyclicFace fs a b u) (k : CyclicFace fs b a d)
    (l : P.loosePair a b) (on : P.onBit j u) (ne : run.paid ⟨a,b,u,d⟩ ≠ 0) :
    P.bridgePair j fs ⟨a,b,u,d⟩ ∧ run.paid ⟨a,b,u,d⟩ = run.jump a b := by
  have s := run.jump_skew a b
  have off : ¬P.onBit j d := by
    intro f
    simp only [paid,signedOpposite,ite_eq_left on,ite_eq_left f] at ne
    omega
  have eq : run.paid ⟨a,b,u,d⟩ = run.jump a b := by simp [paid,signedOpposite,on,off]
  obtain ⟨ba,ad,db⟩ := edges_of_cyclic surf k
  have r := run.anchor ba ad db l.symm off (by omega)
  exact ⟨⟨h,k,l,on,r⟩,eq⟩

theorem AdRun.bridge_either (surf : Surface (cut G v).edge x fs)
    (matchUp : P.pairedTurns fs ts) (m : y ∈ ts) (ne : run.paid y ≠ 0) :
    (P.bridgePair j fs y ∧ run.paid y = run.jump y.src y.dst) ∨
    (P.bridgePair j fs y.flip ∧ run.paid y = run.jump y.dst y.src) := by
  obtain ⟨f,g,h⟩ := P.paired_mem matchUp m
  by_cases on : P.onBit j y.left
  · exact .inl (run.bridge surf f g h on ne)
  have k : P.onBit j y.right := by
    apply byContradiction
    intro r
    simp [paid,signedOpposite,on,r] at ne
  have w := run.paid_flip y
  have r := run.bridge surf g f h.symm k (w ▸ ne)
  exact .inr ⟨r.1,w.symm.trans r.2⟩

end Xinghan.Joint
