import ThirteenSurgeryFold

/-! 经过中间回应点的路，截到第一次接触。 -/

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

theorem until_middle (p : Walk G.edge J a z) (az : a ≠ z) (zb : z ≠ b)
    (n : ¬avoids G J a b z) : avoids G J a z b := by
  obtain ⟨i,e,k⟩ := first_hit p az
  have r : Walk G.edge (fun i => J i ∧ i ≠ b) a i :=
    Fixed.stay_inside k (fun u w => ⟨w.ends.1,fun h => n (h ▸ w)⟩)
  exact r.step (.inr e) ⟨p.ends,zb⟩

theorem middle_legs (p : Walk G.edge J a z) (q : Walk G.edge J b z)
    (za : z ≠ a) (zb : z ≠ b) (n : ¬avoids G J a b z) :
    legs G (fun i => J i ∧ i ≠ a ∧ i ≠ b) z a b := by
  obtain ⟨i,e,k⟩ := first_hit (reverse_walk (until_middle p za.symm zb n)) za
  obtain ⟨j,f,l⟩ := first_hit
    (reverse_walk (until_middle q zb.symm za fun h => n h.symm)) zb
  exact ⟨⟨p.ends,za,zb⟩,fun h => h.2.1 rfl,fun h => h.2.2 rfl,
    ⟨i,e,Fixed.stay_inside k fun _ w => ⟨w.ends.1.1,w.ends.2,w.ends.1.2⟩⟩,
    ⟨j,f,Fixed.stay_inside l fun _ w => ⟨w.ends.1.1,w.ends.1.2,w.ends.2⟩⟩⟩

theorem keep_walk (sub : ∀ i j, G.edge i j → H.edge i j) (p : Walk G.edge J a b) :
    Walk H.edge J a b := by
  induction p with
  | start t => exact .start t
  | step _ e t ih => exact ih.step (.inl (sub _ _ (undirect e))) t

theorem legs.keep (p : legs G K z a b) (sub : ∀ i j, G.edge i j → H.edge i j) :
    legs H K z a b := by
  obtain ⟨i,e,m⟩ := p.fst
  obtain ⟨j,f,n⟩ := p.snd
  exact ⟨p.base,p.left,p.right,⟨i,sub _ _ e,keep_walk sub m⟩,⟨j,sub _ _ f,keep_walk sub n⟩⟩
end Xinghan.Joint.Surgery
