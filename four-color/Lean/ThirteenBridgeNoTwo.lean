import ThirteenBridgeEither

/-! 把内路朝起点的最后一条边删去，若仍能沿外路接回，就违反双色层中每条边必需的条件。 -/

namespace Xinghan.Joint.Bridge

open Xinghan.Joint.Stream Pulse Shore Surgery Core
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

open Xinghan.Kempe (Color Link Two)
open Xinghan.BitFiber (mask)

variable {d₁ : V → Color} {b₀ c₀ : Color}

theorem skip_path (p : Walk G.edge A u v)
    (h : (∀ i, A i → i ≠ x) ∨ (∀ i, A i → i ≠ y))
    (sub : ∀ i, A i → K i) : Walk (skip G x y).edge K u v := by
  induction p with
  | start m => exact .start (sub _ m)
  | @step i j w e t ih =>
    have f := w.ends
    exact ih.step (.inl ⟨undirect e,by grind only,by grind only⟩) (sub _ t)

theorem no_two_paths (t : noBypass G d₁) (ab : a ≠ b) (p : Walk G.edge A a b)
    (q : Walk G.edge B a b) (m : ∀ i, A i → Two d₁ b₀ c₀ i)
    (n : ∀ i, B i → Two d₁ b₀ c₀ i)
    (f : ∀ i, A i → G.edge a i → ¬B i ∧ d₁ a = b₀ ∧ d₁ i = c₀)
    (apart : b₀.1 ≠ c₀.1) : False := by
  obtain ⟨i,e,w⟩ := first_hit (reverse_walk p) ab.symm
  obtain ⟨g,da,di⟩ := f i w.ends.1 e
  apply t a i e (by rwa [mask,mask,da,di])
  rw [da,di]
  exact (skip_path (x := a) (y := i) q (.inr (fun _ z eq => g (eq ▸ z))) n).append
    (skip_path (x := a) (y := i) w (.inl (fun _ z => z.2)) fun _ v => m _ v.1)
end Xinghan.Joint.Bridge
