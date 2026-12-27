import ThirteenInnerPolar

/-! 任一朝向在外侧表上恰贡献一个净单位。 -/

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

noncomputable def Panel.pageAt (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (t : Int) (a : V) := (Q.frame a).page (P.markB a) t

noncomputable def Panel.sideStep (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (t : Int) (a b : V) :=
  (Q.frame a).shiftedAD (Q.frame b) (P.markB a) (P.markB b) t

theorem Panel.mark_pair (P : Panel G v x l f c) (a : V) :
    P.markB a = 0 ∨ P.markB a = 1 := by
  unfold markB unitOf
  split <;> simp

variable (run : AdRun P Q j p₀ q₀)


include run

theorem AdRun.half_edge (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (e : P.wordStep j k fs a b) (t : Int) (ht : t = 0 ∨ t = 1) :
    2 * P.sideStep Q t a b = Q.pulse a b + (P.pageAt Q t b - P.pageAt Q t a) := by
  obtain ⟨u,z,w,v,l,r⟩ := run.step_arc wall surf e
  obtain ⟨h,g⟩ := run.no_gate wall surf e
  have q := v.casesAD (l.symm ▸ h) (r.symm ▸ g) (P.markB a) (P.markB b) t
  rw [l,r] at q
  rw [Panel.sideStep,q]
  rcases run.open_or_zero wall surf e with m|⟨s,y,p⟩
  · have aux := run.lift wall surf
    have eq := page_balance (Q.frame a).fifth_range (Q.frame b).fifth_range
      (aux.tick _ _ m) (aux.pair _ _ m) (P.mark_pair a) (P.mark_pair b) ht
    simp only [Panel.pageAt,Frame.page,m.2.1,m.2.2,not_false_eq_true,true_and,Panel.pulse] at eq ⊢
    grind only
  unfold Panel.pulse at p
  simp [Panel.pulse,p,Panel.pageAt,Frame.page,s,y,unitOf]

theorem AdRun.half_word (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (t : Int) (ht : t = 0 ∨ t = 1) :
    lineSum (P.sideStep Q t) (P.word j k fs) = 1 := by
  have eq (es : List (Edge V)) (sub : es ⊆ P.word j k fs) :
      2 * lineSum (P.sideStep Q t) es =
      lineSum Q.pulse es + lineSum (fun a b => P.pageAt Q t b - P.pageAt Q t a) es := by
    induction es with
    | nil => simp [lineSum]
    | cons z es ih =>
      obtain ⟨a,b⟩ := z
      have h := run.half_edge wall surf (a := a) (b := b) (sub List.mem_cons_self) t ht
      have g := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      rw [line_cons,line_cons,line_cons]
      omega
  have u := eq _ (fun _ m => m)
  rw [run.word_sum surf wall,P.word_balanced run.relation wall surf] at u
  omega

end Xinghan.Joint
