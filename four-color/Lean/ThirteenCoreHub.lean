import ThirteenSurgeryResult

/-! 添回轮心后，任何一张最短面表的可见顶点，在任意三角形外都能到达轮心。 -/

namespace Xinghan.Joint.Core

open Xinghan.Joint.Stream Pulse Shore Surgery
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

theorem hub_path (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (cl : ∀ a b, K a → K b → a ≠ b → (cut G v).edge a b)
    (o : ¬K v) (k : K x) (m : Seen fs a) (off : ¬K a) :
    Walk G.edge (fun i => ¬K i) v a := by
  have f : seam (cut G v) (side G K v) K :=
    ⟨cl,fun x y p n e => (side_seam v (fun i j u z neq => (cl i j u z neq).1)).2 x y p n e.1⟩
  have keep (i) : side G K v (Y i) := by
    by_cases h : K (Y i)
    · exact .inl h
    have e : G.edge v (Y i) := (w.rim.2 _).mp (by cases i <;> simp)
    exact .inr (.step (.start o) (.inl e) h)
  exact (q.kept (rim_clean w) f keep k m).resolve_left off

theorem around (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (xy : (cut G v).edge x y) (xz : (cut G v).edge x z) (yz : (cut G v).edge y z)
    (m : Seen fs a) (off : avoid3 x y z a) : Walk G.edge (avoid3 x y z) v a := by
  let K := fun i => i = x ∨ i = y ∨ i = z
  have cl : ∀ i j, K i → K j → i ≠ j → (cut G v).edge i j := by
    have := (cut G v).symm xy
    have := (cut G v).symm xz
    have := (cut G v).symm yz
    unfold K
    grind only
  have h := hub_path w q cl
    (show ¬K v from by unfold K; have := xy.2; have := xz.2; grind only)
    (show K x from .inl rfl) m (by unfold K; unfold avoid3 at off; grind only)
  exact Fixed.stay_inside h fun i r => by
    have := r.ends
    unfold K at this
    unfold avoid3
    grind only

theorem around_pair (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (xy : (cut G v).edge x y) (xz : (cut G v).edge x z) (yz : (cut G v).edge y z)
    (m : Seen fs a) (n : Seen fs b) (p : avoid3 x y z a) (r : avoid3 x y z b) :
    Walk G.edge (avoid3 x y z) a b :=
  (reverse_walk (around w q xy xz yz m p)).append (around w q xy xz yz n r)
end Xinghan.Joint.Core
