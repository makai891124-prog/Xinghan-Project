import ThirteenLinkageRim

/-! 一层边界相连且另一层无圈时，沿本层邻边相容的面标记必定恒定。 -/

namespace Xinghan.Joint.Linkage

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support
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


variable {D₀ : Face V → Prop} {t r : Face V}

def along (Y : Seat → V) (A : V → Prop) :=
  ∃ u, ∀ x y, A x → outer Y x y → Walk (outer Y) A x u

theorem coherent.constant (q : coherent fs A D₀) (w : Fixed.Wheel G v Y)
    (m : Surgery.minimum (cut G v) Y fs)
    (f : forest (cut G v) (fun i => ¬A i)) (rim : along Y A)
    (h : t ∈ fs) (g : r ∈ fs) (d : D₀ t) : D₀ r := by
  apply Classical.byContradiction
  intro n
  have s := minimalFlow.of_min m (rim_clean w)
  obtain ⟨x,a,p⟩ := q.starts s m.1.1 f h d
  obtain ⟨y,b,u⟩ := q.complement.starts s m.1.1 f g n
  obtain ⟨z,k⟩ := rim
  have l : Walk (outer Y) A x y := by
    obtain ⟨i,v⟩ := p
    obtain ⟨j,r⟩ := u
    exact (k _ _ a (on_rim m.1 (q.hit a v))).append
      (reverse_walk (k _ _ b (on_rim m.1 (q.complement.hit b r))))
  have j := q.follow w m.1 p l
  obtain ⟨i,v⟩ := u
  exact q.against b (q.both w m.1 b j (on_rim m.1 (q.complement.hit b v))) v

end Xinghan.Joint.Linkage
