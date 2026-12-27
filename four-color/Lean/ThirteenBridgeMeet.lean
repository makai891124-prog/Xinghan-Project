import ThirteenBridgeBand

/-! 同一图上外路的一次分裂。排除内外两种单类路径后，任意指定支撑都含新的换类点。 -/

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
variable {d₀ d₁ : V → Color} {b₀ b₁ c₀ : Color}

theorem meet_third (ab : a ≠ b) (ok : Boundary.Proper G.edge d₁)
    (ne : b₁ ≠ c₀) (p : Walk G.edge (band A d₁ b₁ c₀) a b)
    (n : ¬Walk G.edge (fun i => ¬J i ∧ Two d₁ b₁ c₀ i) a b)
    (off : ∀ i, d₁ i = c₀ → ¬J i)
    (m : ¬ Walk G.edge (fun i => band A d₁ b₁ c₀ i ∧ half G A J d₁ b₁ c₀ i) a b) :
    ∃ z, z ≠ a ∧ z ≠ b ∧ meeting G A J d₁ b₁ c₀ z := by
  apply Classical.byContradiction
  intro g
  have h := monochrome p ab (band.covered ok A J b₁ c₀)
    (fun i k u v => Classical.byContradiction fun l =>
      g ⟨i,(not_or.mp l).1,(not_or.mp l).2,half.both ne k u v⟩)
  apply n
  refine Fixed.stay_inside (h.resolve_left m) ?_
  intro i w
  exact ⟨w.ends.2.elim And.right (fun r => off i r.1),w.ends.1.2⟩

theorem no_inner (ab : a ≠ b) (t : noBypass G d₀) (ok : Boundary.Proper G.edge d₁)
    (ne : c₀.1 ≠ b₀.1) (m : d₀ a = c₀) (r : d₁ a = c₀)
    (outerPath : Walk G.edge (fun i => ¬J i ∧ Two d₀ b₀ c₀ i) a b)
    (same : ∀ i, d₁ i = b₁ → J i → d₀ i = b₀)
    (contact : ∀ i, d₁ i = c₀ → (∃ w, J w ∧ G.edge i w) → d₀ i = c₀) :
    ¬Walk G.edge (fun i => band A d₁ b₁ c₀ i ∧ half G A J d₁ b₁ c₀ i) a b := by
  intro p
  apply no_two_paths t ab p outerPath _ (fun _ h => Or.symm h.2) _ ne
  · rintro i ⟨_,g|⟨h,w,_,_,j,e⟩⟩
    · exact .inr (same _ g.1 g.2)
    exact .inl (contact _ h ⟨w,j,e⟩)
  intro i h e
  have k := h.2.resolve_right (fun v => ok _ _ e (r.trans v.1.symm))
  exact ⟨fun g => g.1 k.2,m,same _ k.1 k.2⟩
end Xinghan.Joint.Bridge
