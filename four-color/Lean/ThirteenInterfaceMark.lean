import ThirteenBridgeResult

/-! 任意二分下沿单色边恒定的两个标记给出一个可积的跨组权。 -/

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

def stable (G : Graph V) (h : V → Bool) (A : V → Prop) :=
  ∀ i j, G.edge i j → h i = h j → (A i ↔ A j)

theorem closed_mark (p : stable G h A) (q : stable G h B) :
    closed G (between A B) := by
  have k : flatOff G (fun _ => False) (between A B) := by
    apply binary_flat (Pulse.turn A B) h
    intro x y e _ _ v z
    simp only [between,p x y e v,q x y e v]
  exact fun _ _ _ f g r => k _ _ _ f g r id id id

theorem const_on (p : Walk G.edge K a b) (ψ : V → Int)
    (f : ∀ i j, G.edge i j → W i j = ψ j - ψ i)
    (k : ∀ i j, K i → K j → W i j = 0) : ψ a = ψ b := by
  induction p with
  | start => rfl
  | step p e t ih =>
    have := f _ _ (undirect e)
    have := k _ _ p.ends t
    omega

theorem marked_exit (span : TriangleSpan G.edge) (p : stable G h J)
    (q : stable G h B) (d : ∀ i, J i → ¬B i)
    (i : Walk G.edge J u v) (o : Walk G.edge (fun x => ¬J x) a b)
    (ua : G.edge u a) (vb : G.edge v b) (c : B a) : B b := by
  obtain ⟨ψ,r⟩ := span.exact (Pulse.turn J B) (closed_mark p q)
  have s := const_on i ψ r (fun x y a b => by simp [between,unitOf,d _ a,d _ b])
  have t := const_on o ψ r (fun x y a b => by simp [between,unitOf,a,b])
  have m := r _ _ ua
  have n := r _ _ vb
  have g := (reverse_walk i).ends
  have k := (reverse_walk o).ends
  apply Classical.byContradiction
  intro l
  simp only [between,unitOf,g,i.ends,k,o.ends,c,l] at m n
  simp at m n
  omega
end Xinghan.Joint.Interface
