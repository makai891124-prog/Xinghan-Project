import ThirteenBoundaryReply

/-! 任意三条外部接线可同时收缩到一处。允许重复点、共同前缀或中途相交。 -/

namespace Xinghan.Joint.Shore

open Xinghan.Joint.Stream Pulse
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

theorem pack_arms (m : arm G K a x) (n : arm G K b x) (p : arm G K c x) :
    ∃ (H : Graph V) (A : V → Prop), Folded G H A x ∧ (∀ i, A i → K i) ∧
      (¬K a → H.edge x a) ∧ (¬K b → H.edge x b) ∧ (¬K c → H.edge x c) := by
  obtain ⟨u,h,l⟩ := m
  obtain ⟨v,g,r⟩ := n
  obtain ⟨w,k,q⟩ := p
  obtain ⟨I,S,f,i,sub⟩ := fold_walk l
  obtain ⟨J,T,t,j,z,a₀⟩ := keep_tree r f sub f.root
  obtain ⟨H,A,d,e,y,b₀⟩ := keep_tree q t j t.root
  exact ⟨H,A,d,e,fun no => d.front _ _ (y _ (z _ i)) (no ∘ e _) (G.symm h),
    fun no => d.front _ _ (y _ a₀) (no ∘ e _) (G.symm g),
    fun no => d.front _ _ b₀ (no ∘ e _) (G.symm k)⟩

theorem outside_arm (m : arm G K a x) (f : Folded G H M y)
    (no : ¬M a) (dis : ∀ i, K i → ¬M i) : arm H K a x := by
  obtain ⟨b,e,p⟩ := m
  exact ⟨b,f.outer _ _ no (dis _ p.ends) e,outside_walk p f dis⟩

def avoids (G : Graph V) (J : V → Prop) (a b c : V) :=
  Walk G.edge (fun x => J x ∧ x ≠ c) a b

theorem avoids.symm (m : avoids G J a b c) : avoids G J b a c := reverse_walk m

end Xinghan.Joint.Shore
