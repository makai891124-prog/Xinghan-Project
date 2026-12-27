import ThirteenBoundaryCoreShortcut

/-! 逐段替换任意长的隐藏绕路，全程保持原顶点谓词和同一张最小表。 -/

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


theorem trim_to_table (q : Surface H.edge Y fs)
    (bridge : ∀ x y, J x → J y → Seen fs x → Seen fs y → x ≠ y →
      Walk G.edge (fun i => Seen fs i → i = x ∨ i = y) x y → touches fs x y)
    (m : Seen fs a) (n : Seen fs b) (p : Walk G.edge J a b) :
    Walk (support H fs).edge J a b := by
  suffices t : ∃ z, Seen fs z ∧ Walk (support H fs).edge J a z ∧
      Walk G.edge (fun i => Seen fs i → i = z) z b by
    obtain ⟨z,_,l,k⟩ := t
    exact (k.ends n).symm ▸ l
  clear n
  induction p with
  | start g => exact ⟨a,m,.start g,.start fun _ => rfl⟩
  | @step x y _ e g ih =>
    obtain ⟨z,t,l,k⟩ := ih
    by_cases h : Seen fs y
    · by_cases u : z = y
      · subst y
        exact ⟨z,t,l,.start fun _ => rfl⟩
      have edge := bridge z y l.ends g t h u
        (.step (Fixed.stay_inside k fun _ r f => .inl (r.ends f)) e (fun _ => .inr rfl))
      exact ⟨y,h,l.step (.inl ⟨adjacent_table edge q,edge⟩) g,.start fun _ => rfl⟩
    exact ⟨z,t,l,k.step e fun r => (h r).elim⟩

theorem project_walk (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (off : ∀ i, ¬J (Y i))
    (m : Seen fs a) (n : Seen fs b) (p : Walk G.edge J a b) :
    Walk (support (cut G v) fs).edge J a b :=
  trim_to_table q.1 (fun _ _ x _ => shortcut w q (fun i r => off i (r.symm ▸ x))) m n p

theorem keep_visible (w : Fixed.Wheel G v Y) (q : Surgery.minimum (cut G v) Y fs)
    (off : ∀ i, ¬J (Y i))
    (m : Seen fs a) (n : Seen fs b) (p : Walk (cut G v).edge J a b) :
    Walk (cut G v).edge (fun i => Seen fs i ∧ J i) a b :=
  inside_support (project_walk w q off m n (keep_walk (G := cut G v) (fun _ _ e => e.1) p)) m

end Xinghan.Joint.BoundaryCore
