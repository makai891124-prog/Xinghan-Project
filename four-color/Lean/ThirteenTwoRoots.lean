import ThirteenCrossing

/-! 两个小块对同一个真实 BC 分量的要求不能落在同一顶点。 -/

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

def Panel.oppositeContacts (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (j : K G v x l c) (p₀ q₀ : Bool) :=
  ∃ u w, u ≠ w ∧ Reach (cut G v).edge c u w ∧ P.contactAt Q j p₀ u ∧
    P.contactAt R j q₀ w ∧ ∀ σ : Bits G v x l c,
      (σ j = p₀ → P.start σ u = f B ∧ P.start σ w = f C) ∧
      (σ j = q₀ → P.start σ u = f C ∧ P.start σ w = f B)

theorem Panel.cross_both (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') (bad : ¬ DoubleUse G v) (rim : RimLaw (cut G v).edge x)
    (same : Same (lanePin x l) c c') (other : Same (lanePin x l) c c'')
    (pass : P.throughAll Q) (again : P.throughAll R)
    (out : P.outBC j) {p₀ q₀ : Bool} (ne : p₀ ≠ q₀)
    (spec : ∀ σ, (P.leads Q σ ↔ σ j = p₀) ∧ (P.leads R σ ↔ σ j ≠ p₀) ∧
      (P.comes Q σ ↔ σ j = q₀) ∧ (P.comes R σ ↔ σ j ≠ q₀)) :
    P.oppositeContacts Q R j p₀ q₀ := by
  obtain ⟨u,hu⟩ := P.crossing Q bad rim same pass out ne
    (fun σ => (spec σ).1) (fun σ => (spec σ).2.2.1)
  have two {a b d : Bool} (e : a ≠ b) : d ≠ a ↔ d = b := by
    cases a <;> cases b <;> cases d <;> simp_all
  obtain ⟨w,hw⟩ := P.crossing R bad rim other again out (Ne.symm ne)
    (fun σ => (spec σ).2.1.trans (two ne)) (fun σ => (spec σ).2.2.2.trans (two (Ne.symm ne)))
  have left (σ : Bits G v x l c) (h : σ j = p₀) := (hu.2.2.2.1 σ h).1
  have right (σ : Bits G v x l c) (h : σ j = q₀) := (hw.2.2.2.1 σ h).1
  have reach : Reach (cut G v).edge c u w := by
    have a := mem_of_tag hu.1
    have b := mem_of_tag hw.1
    obtain ⟨_,_,m⟩ := j.property
    rw [m] at a b
    exact (Reduction.reverse_walk a).append b
  have atW (σ : Bits G v x l c) (h : σ j = p₀) : P.start σ w = f C := by
    apply (P.bc_two (P.frame_bc.mp (out _ hw.1).1) σ).resolve_left
    exact fun e => ne (h.symm.trans ((P.at_tag hw.1 σ (fun _ => q₀)).mp
      (e.trans (right (fun _ => q₀) rfl).symm)))
  have atU (σ : Bits G v x l c) (h : σ j = q₀) : P.start σ u = f C := by
    apply (P.bc_two (P.frame_bc.mp (out _ hu.1).1) σ).resolve_left
    exact fun e => ne ((P.at_tag hu.1 (fun _ => p₀) σ).mp
      ((left (fun _ => p₀) rfl).trans e.symm) |>.trans h)
  refine ⟨u,w,?_,reach,hu,hw,fun σ =>
    ⟨fun h => ⟨left σ h,atW σ h⟩,fun h => ⟨atU σ h,right σ h⟩⟩⟩
  intro eq
  have e := atW (fun _ => p₀) rfl
  rw [← eq,left _ rfl] at e
  exact nomatch P.chart.separate e

def Panel.contactFork (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (R : Panel G v x l f c'') :=
  P.tenFork Q R ∧
  ∃ (a : V) (j : K G v x l c) (b d : Bool),
    a ∈ l ∧ P.onBit j a ∧ P.returnsAt j a ∧
    (∀ σ, (P.leads Q σ ↔ σ j = b) ∧ (P.leads R σ ↔ σ j ≠ b) ∧
      (P.comes Q σ ↔ σ j = d) ∧ (P.comes R σ ↔ σ j ≠ d)) ∧
    (((P.frame a).ad ∧ (b = d ↔ P.rSide a)) ∨
     (P.outBC j ∧ b ≠ d ∧ P.oppositeContacts Q R j b d))

theorem Trio.contacts (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (rim : RimLaw (cut G v).edge x) (k : P.tenFork Q R) : P.contactFork Q R := by
  refine ⟨k,?_⟩
  obtain ⟨_,_,pass,again,a,j,b,d,ma,t,side,eq,spec,ten⟩ := k.1
  refine ⟨a,j,b,d,ma,t,ten,spec,?_⟩
  by_cases ad : (P.frame a).ad
  · exact .inl ⟨ad,by simpa only [ad,true_and] using eq⟩
  have bc := not_not.mp (mt (P.frame_good a).mpr ad)
  have out := P.out_of_one t bc (side.resolve_left ad)
  have ne : b ≠ d := fun e => ad (eq.mp e).1
  exact .inr ⟨out,ne,P.cross_both Q R bad rim h.ab h.ac pass again out ne spec⟩

theorem Trio.two_roots (h : Trio P Q R) (bad : ¬ DoubleUse G v)
    (rim : RimLaw (cut G v).edge x) :
    P.contactFork Q R ∨ Q.contactFork R P ∨ R.contactFork P Q := by
  rcases h.ten_motion bad rim with t|t|t
  · exact .inl (h.contacts bad rim t)
  · exact .inr (.inl (h.rot.contacts bad rim t))
  · exact .inr (.inr (h.rot.rot.contacts bad rim t))

end Xinghan.Joint
