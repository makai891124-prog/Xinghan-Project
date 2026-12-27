import ThirteenBoundaryCoreArms

/-! 四条路共享的内部作为同一个集合收缩，保留所有终点和外部边。 -/

namespace Xinghan.Joint.BoundaryCore

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl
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


theorem four_arms (m : arm G K a x) (n : arm G K b x)
    (p : arm G K c x) (r : arm G K d x) :
    ∃ (H : Graph V) (A : V → Prop), Folded G H A x ∧ (∀ i, A i → K i) ∧
      (¬K a → H.edge x a) ∧ (¬K b → H.edge x b) ∧
        (¬K c → H.edge x c) ∧ (¬K d → H.edge x d) := by
  obtain ⟨u,h,l⟩ := m
  obtain ⟨v,g,t⟩ := n
  obtain ⟨w,k,q⟩ := p
  obtain ⟨z,f,s⟩ := r
  obtain ⟨I,S,o,i,sub⟩ := fold_walk l
  obtain ⟨J,T₀,o₀,j,z₀,a₀⟩ := keep_tree t o sub o.root
  obtain ⟨L,B₀,o₁,e,y,b₀⟩ := keep_tree q o₀ j o₀.root
  obtain ⟨H,A,m₁,g₁,j₁,c₀⟩ := keep_tree s o₁ e o₁.root
  exact ⟨H,A,m₁,g₁,
    fun no => m₁.front _ _ (j₁ _ (y _ (z₀ _ i))) (no ∘ g₁ _) (G.symm h),
    fun no => m₁.front _ _ (j₁ _ (y _ a₀)) (no ∘ g₁ _) (G.symm g),
    fun no => m₁.front _ _ (j₁ _ b₀) (no ∘ g₁ _) (G.symm k),
    fun no => m₁.front _ _ c₀ (no ∘ g₁ _) (G.symm f)⟩

end Xinghan.Joint.BoundaryCore
