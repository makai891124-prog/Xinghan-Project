import ThirteenJointBit

/-! 恰好三块的同位分支与十步动作。 -/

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
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {c'' : V → Color} {R : Panel G v x l f c''}


/-- 大块十步后回到自身，指定一位在每一行按同一规则作用。 -/
def Panel.returnsAt (P : Panel G v x l f c) (j : K G v x l c) (a : V) :=
  ∀ σ, ∃ τ, P.send (P.half σ) = P.start τ ∧
    (τ j = σ j ↔ (P.frame a).ad ∧ P.rSide a)

def Panel.pairedFork (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') :=
  P.space.length = 2*Q.space.length ∧ Q.space.length = R.space.length ∧
  P.throughAll Q ∧ P.throughAll R ∧
  ∃ (a : V) (j : K G v x l c) (b d : Bool),
    a ∈ l ∧ tag (cut G v).edge (lanePin x l) c a = some j ∧
    ((P.frame a).ad ∨ ¬P.rSide a) ∧
    (b = d ↔ (P.frame a).ad ∧ P.rSide a) ∧
    (∀ σ, (P.leads Q σ ↔ σ j = b) ∧ (P.leads R σ ↔ σ j ≠ b) ∧
      (P.comes Q σ ↔ σ j = d) ∧ (P.comes R σ ↔ σ j ≠ d)) ∧
    P.returnsAt j a

theorem Panel.full_ten (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (same : Same (lanePin x l) c c')
    (all : P.throughAll Q) (lead : P.leads Q σ) :
    ∃ τ, P.send (P.half σ) = P.start τ ∧ P.comes Q τ := by
  obtain ⟨ok,pin⟩ := P.half_valid (P.all_live_of_bad bad σ)
  have m := Q.space_spec.mpr ⟨⟨ok,fun u h => (pin u h).trans (same u h).symm⟩,lead⟩
  obtain ⟨η,e⟩ := Q.space_code m
  obtain ⟨τ,g⟩ := (all η).2
  rw [e]
  exact ⟨τ,g,η,g⟩

theorem Trio.paired (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (rim : RimLaw (cut G v).edge x)
    (ep : (cut G v).edge (x p) u) (eq : (cut G v).edge (x q) u)
    (matchBit : mask c' u = mask c'' u) : P.pairedFork Q R := by
  obtain ⟨opp,m,n⟩ := h.weights bad rim ep eq matchBit
  have both := h.branches bad ep eq matchBit opp m n
  have big : 2*P.space.length = (P.space ++ Q.space ++ R.space).length := by
    simp only [List.length_append]; omega
  have left := P.through_large Q bad h.ab h.left h.full rim big
  have right := P.through_large R bad h.ac h.right h.full rim big
  obtain ⟨a,j,b,d,ma,tagged,side,spin,lead,come⟩ := P.both_directions Q bad h.ab rim left m
  have rest (σ) := (both σ).1.trans (not_congr (lead σ))
  have prev (σ) := (both σ).2.trans (not_congr (come σ))
  refine ⟨m,n,left,right,a,j,b,d,ma,tagged,side,spin,
    fun σ => ⟨lead σ,rest σ,come σ,prev σ⟩,?_⟩
  intro σ
  by_cases k : σ j = b
  · obtain ⟨τ,g,vq⟩ := P.full_ten Q bad h.ab left ((lead σ).mpr k)
    refine ⟨τ,g,?_⟩
    rw [k,(come τ).mp vq,eq_comm]
    exact spin
  obtain ⟨τ,g,vr⟩ := P.full_ten R bad h.ac right ((rest σ).mpr k)
  refine ⟨τ,g,?_⟩
  rw [Bool.eq_not_of_ne k,Bool.eq_not_of_ne ((prev τ).mp vr)]
  simpa using (eq_comm.trans spin : d = b ↔ _)

theorem Trio.both_directions (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (rim : RimLaw (cut G v).edge x) :
    P.pairedFork Q R ∨ Q.pairedFork R P ∨ R.pairedFork P Q := by
  obtain ⟨u,ep,eq⟩ := rim.pq P.wheel
  by_cases k : mask c' u = mask c'' u
  · exact .inl (h.paired bad rim ep eq k)
  by_cases g : mask c'' u = mask c u
  · exact .inr (.inl (h.rot.paired bad rim ep eq g))
  exact .inr (.inr (h.rot.rot.paired bad rim ep eq
    ((Bool.eq_not_of_ne (Ne.symm g)).trans (Bool.eq_not_of_ne k).symm)))

end Xinghan.Joint
