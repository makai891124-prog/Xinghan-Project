import ThirteenInterfaceClasses

/-! 内侧路径回放只需要颜色角色相同，两行实际色名可以不同。 -/

namespace Xinghan.Joint.Interface

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge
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
variable {d₀ d₁ : V → Color} {b₀ b₁ c₀ c₁ : Color}

theorem interior_impossible (ab : a ≠ b) (t : noBypass G d₀) (ok : Boundary.Proper G.edge d₁)
    (ne : c₀.1 ≠ b₀.1) (m : d₀ a = c₀) (r : d₁ a = c₁)
    (outerPath : Walk G.edge (fun i => ¬J i ∧ Two d₀ b₀ c₀ i) a b)
    (same : ∀ i, d₁ i = b₁ → J i → d₀ i = b₀)
    (contact : ∀ i, d₁ i = c₁ → (∃ w, J w ∧ G.edge i w) → d₀ i = c₀) :
    ¬Walk G.edge (fun i => band A d₁ b₁ c₁ i ∧ half G A J d₁ b₁ c₁ i) a b := by
  intro p
  apply no_two_paths t ab p outerPath _ (fun _ h => Or.symm h.2) _ ne
  · rintro i ⟨_,g|⟨h,w,_,_,j,e⟩⟩
    · exact .inr (same _ g.1 g.2)
    exact .inl (contact _ h ⟨w,j,e⟩)
  intro i h e
  have k := h.2.resolve_right (fun v => ok _ _ e (r.trans v.1.symm))
  exact ⟨fun g => g.1 k.2,m,same _ k.1 k.2⟩
end Xinghan.Joint.Interface
