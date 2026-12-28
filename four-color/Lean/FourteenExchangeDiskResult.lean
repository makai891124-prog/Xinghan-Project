import FourteenExchangeDiskMandatory

/-! 每行都有 BD 路，两行却无法共用一条。边界与第一位都保持。改动边界后中心可以补回。 -/

namespace Xinghan.Joint.ExchangeDisk

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

open Xinghan.Joint.Completion (tones)
open Xinghan.Kempe (Link Two)
open Point
variable {g : Point → Color} {z : Point}

def shared (x : Point) :=
  Two (initial false) cb cd x ∧ Two (initial true) cb cd x

theorem isolated (e : disk.edge z T) : ¬shared z := by
  obtain ⟨r,h,_⟩ := e
  rcases r with k|k <;> cases k <;> simp_all [shared,Two,initial,ca,cb,cc,cd,tones]

theorem no_common : ¬ Walk disk.edge shared Q T := by
  intro p
  cases p with
  | step t e _ => exact isolated (e.elim id (fun k => disk.symm k)) t.ends

theorem frozen (t : Bool) :
    SilentCut.same_boundary disk rim (initial false) (initial t) := by
  refine ⟨start_good t,?_,?_⟩
  · funext x
    cases x <;> simp [Repaint.first,initial] <;> split <;> rfl
  intro i
  cases i <;> rfl

theorem exact_pair (a : standard g) (u : Repaint.first g = Repaint.first (initial false)) :
    ∃ t, ∀ z, z ≠ O → g z = initial t z := by
  have d := forced_d a
  obtain ⟨e,p,q,r,s,f⟩ := a
  have i := e I U ⟨.inl .eIU,by simp⟩
  have j := e W V ⟨.inl .eWV,by simp⟩
  have k := congrFun u I
  have l := congrFun u V
  have m := congrFun u W
  change (g I).1 = false at k
  change (g V).1 = true at l
  change (g W).1 = true at m
  have a₁ := palette (g I)
  have a₂ := palette (g V)
  have a₃ := palette (g W)
  have b : g I = ca ∧ ((g V = cb ∧ g W = cc) ∨ (g V = cc ∧ g W = cb)) := by
    simp only [ca,cb,cc,cd,tones] at d a₁ a₂ a₃ ⊢
    grind only
  rcases b with ⟨v,⟨x,y⟩|⟨x,y⟩⟩
  · refine ⟨false,?_⟩
    intro z h
    cases z <;> simp [initial,p,q,r,s,f,d,v,x,y] at *
  refine ⟨true,?_⟩
  intro z h
  cases z <;> simp [initial,p,q,r,s,f,d,v,x,y] at *

theorem order_of_choices :
    (∀ g, standard g → Link disk.edge g cb cd Q T) ∧
    (¬ Walk disk.edge (fun x => ∀ g, standard g → Two g cb cd x) Q T) ∧
    Colorable graph.edge := by
  refine ⟨fun _ a => (both a).2,?_,finish,finished⟩
  intro t
  apply no_common
  have h {x y} (e : Walk disk.edge (fun p => ∀ g, standard g → Two g cb cd p) x y) :
      Walk disk.edge shared x y := by
    induction e with
    | start b => exact .start ⟨b _ (start false),b _ (start true)⟩
    | step _ r b ih => exact .step ih r ⟨b _ (start false),b _ (start true)⟩
  exact h t

end Xinghan.Joint.ExchangeDisk
