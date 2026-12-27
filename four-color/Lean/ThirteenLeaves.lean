import ThirteenMotion

/-! 先读大块的分支，再从两个小块的任意起点出发读满十步。 -/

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

def Panel.goesTo (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  ∀ σ, ∃ η, P.send (P.half σ) = Q.start η

theorem Panel.returns_move (P : Panel G v x l f c)
    (bad : ¬ DoubleUse G v) (rim : RimLaw (cut G v).edge x)
    (h : P.goesTo P) : P.movesBC := by
  intro σ
  obtain ⟨τ,k⟩ := h σ
  obtain ⟨u,j,g,bc,ne⟩ := P.some_bc_changes bad rim k
  exact ⟨τ,u,j,k,g,bc,ne⟩

theorem Panel.read_block (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬ DoubleUse G v) (same : Same (lanePin x l) c c')
    (lead : P.leads Q σ) : ∃ η, P.half σ = Q.start η := by
  obtain ⟨ok,pin⟩ := P.half_valid (P.all_live_of_bad bad σ)
  exact Q.space_code (Q.space_spec.mpr ⟨⟨ok,fun u h => (pin u h).trans (same u h).symm⟩,lead⟩)

theorem Panel.leaf_travel (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'')
    (bad : ¬ DoubleUse G v) (same : Same (lanePin x l) c c'')
    (through : P.throughAll Q) (k : ∀ σ, P.comes Q σ → P.leads R σ) :
    Q.goesTo R := by
  intro η
  obtain ⟨σ,eq⟩ := (through η).2
  rw [eq]
  exact P.read_block R bad same (k σ ⟨η,eq⟩)

def Panel.tenFork (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') :=
  P.pairedFork Q R ∧ P.movesBC ∧
  ((Q.movesBC ∧ R.movesBC) ∨ (Q.goesTo R ∧ R.goesTo Q))

theorem Panel.paired_motion (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'')
    (bad : ¬ DoubleUse G v) (rim : RimLaw (cut G v).edge x)
    (same : Same (lanePin x l) c c') (other : Same (lanePin x l) c c'')
    (fork : P.pairedFork Q R) : P.tenFork Q R := by
  refine ⟨fork,?_⟩
  obtain ⟨_,_,through,left,a,j,b,d,_,_,_,_,spec,ten⟩ := fork
  have back : P.goesTo P := fun σ => (ten σ).imp fun _ h => h.1
  refine ⟨P.returns_move bad rim back,?_⟩
  by_cases h : b = d
  · subst d
    have q := P.leaf_travel Q Q bad same through (fun σ =>
      fun t₁ => (spec σ).1.mpr ((spec σ).2.2.1.mp t₁))
    have r := P.leaf_travel R R bad other left (fun σ =>
      fun t₁ => (spec σ).2.1.mpr ((spec σ).2.2.2.mp t₁))
    exact .inl ⟨Q.returns_move bad rim q,R.returns_move bad rim r⟩
  right
  constructor
  · apply P.leaf_travel Q R bad other through
    intro σ hit
    exact (spec σ).2.1.mpr (fun t₁ => h (t₁.symm.trans ((spec σ).2.2.1.mp hit)))
  apply P.leaf_travel R Q bad same left
  intro σ hit
  exact (spec σ).1.mpr
    ((Bool.eq_not_of_ne ((spec σ).2.2.2.mp hit)).trans (Bool.eq_not_of_ne h).symm)

theorem Trio.ten_motion (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (rim : RimLaw (cut G v).edge x) :
    P.tenFork Q R ∨ Q.tenFork R P ∨ R.tenFork P Q := by
  rcases h.both_directions bad rim with k|k|k
  · exact .inl (P.paired_motion Q R bad rim h.ab h.ac k)
  · exact .inr (.inl (Q.paired_motion R P bad rim h.rot.ab h.rot.ac k))
  exact .inr (.inr (R.paired_motion P Q bad rim h.rot.rot.ab h.rot.rot.ac k))

end Xinghan.Joint
