import ThirteenHexagonResult

/-! 在两类交替的边上，把任意路拆成纯内段与纯外段。 -/

namespace Xinghan.Joint.Split

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon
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


variable {S T : V → Prop} {r w : V}

def segment (G : Graph V) (K A : V → Prop) (x y : V) :=
  Walk G.edge (fun i => K i ∧ A i) x y

theorem invariant (p : Walk G.edge K a b) (u : S a) (v : S b) (g : T a)
    (d : cover G K A B) (cross : ∀ z, K z → A z → B z → S z)
    (step : ∀ x y, S x → S y → T x →
      (segment G K A x y ∨ segment G K B x y) → T y) : T b := by
  have aux {z} (w : Walk G.edge K a z) :
      (S z ∧ T z) ∨ ∃ x, S x ∧ T x ∧ (segment G K A x z ∨ segment G K B x z) := by
    induction w with
    | start => exact .inl ⟨u,g⟩
    | @step i j w e k ih =>
      have r := w.ends
      have m := d _ _ (undirect e) r k
      right
      rcases ih with t|⟨x,f,h,l|l⟩
      · refine ⟨i,t.1,t.2,?_⟩
        rcases m with t|t
        · exact .inl (.step (.start ⟨r,t.1⟩) e ⟨k,t.2⟩)
        exact .inr (.step (.start ⟨r,t.1⟩) e ⟨k,t.2⟩)
      · rcases m with t|t
        · exact ⟨x,f,h,.inl (.step l e ⟨k,t.2⟩)⟩
        have s := cross _ r l.ends.2 t.1
        exact ⟨i,s,step _ _ f s h (.inl l),.inr (.step (.start ⟨r,t.1⟩) e ⟨k,t.2⟩)⟩
      rcases m with t|t
      · have s := cross _ r t.1 l.ends.2
        exact ⟨i,s,step _ _ f s h (.inr l),.inl (.step (.start ⟨r,t.1⟩) e ⟨k,t.2⟩)⟩
      exact ⟨x,f,h,.inr (.step l e ⟨k,t.2⟩)⟩
  rcases aux p with g|⟨x,f,h,l⟩
  · exact g.2
  exact step _ _ f v h l

end Xinghan.Joint.Split
