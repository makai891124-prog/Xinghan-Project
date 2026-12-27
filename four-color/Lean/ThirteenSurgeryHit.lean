import ThirteenSurgeryOutside

/-! 给定可重复的路径，保留到达指定端点之前的第一段。 -/

namespace Xinghan.Joint.Surgery

open Xinghan.Joint.Stream Pulse Shore
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

theorem first_hit (p : Walk G.edge K a b) (n : a ≠ b) :
    arm G (fun i => K i ∧ i ≠ b) b a := by
  have step {v} (w : Walk G.edge K a v) :
      arm G (fun i => K i ∧ i ≠ b) b a ∨ Walk G.edge (fun i => K i ∧ i ≠ b) a v := by
    induction w with
    | start m => exact .inr (.start ⟨m,n⟩)
    | @step i j _ e k ih =>
      rcases ih with h|h
      · exact .inl h
      by_cases q : j = b
      · subst j
        exact .inl ⟨i,G.symm (undirect e),h⟩
      exact .inr (h.step e ⟨k,q⟩)
  exact (step p).resolve_right (fun r => r.ends.2 rfl)

theorem arm_walk (k : arm G K b a) :
    Walk G.edge (fun i => K i ∨ i = b) a b := by
  obtain ⟨w,e,p⟩ := k
  exact (show Walk G.edge (fun i => K i ∨ i = b) a w from
    Fixed.stay_inside p (fun _ q => .inl q.ends)).step (.inr e) (.inr rfl)

theorem trim_arm (k : arm G K b a) (n : a ≠ b) :
    arm G (fun i => K i ∧ i ≠ b) b a := by
  obtain ⟨w,e,p⟩ := first_hit (arm_walk k) n
  exact ⟨w,e,Fixed.stay_inside p fun _ q => ⟨q.ends.1.resolve_right q.ends.2,q.ends.2⟩⟩

theorem arm_at (m : K a) (e : G.edge a b) : arm G K b a :=
  ⟨a,G.symm e,.start m⟩

theorem arm_turn (p : arm G K b a) (q : arm G K c a) :
    Walk G.edge (fun i => K i ∨ i = b ∨ i = c) b c :=
  (reverse_walk (Fixed.stay_inside (arm_walk p)
    (fun _ h => h.ends.imp_right Or.inl))).append
      (Fixed.stay_inside (arm_walk q) fun _ h => h.ends.imp_right Or.inr)

end Xinghan.Joint.Surgery
