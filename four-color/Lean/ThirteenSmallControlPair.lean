import ThirteenSmallControlBudget

/-! 三点以内的连通分量只容许一对不相邻的不同顶点。 -/

namespace Xinghan.Joint.SmallControl

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split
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


variable {t r : Face V} {s₀ : List (Face V)}

theorem covered3.full (m : covered3 J) (p : J a) (q : J b) (r : J c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (h : J x) :
    x = a ∨ x = b ∨ x = c := by
  obtain ⟨d,e,z,f⟩ := m
  have := f _ p
  have := f _ q
  have := f _ r
  have := f _ h
  grind only

theorem covered3.middle (m : covered3 J) (p : Walk G.edge J a b)
    (n : a ≠ b) (g : ¬G.edge a b) :
    ∃ c, G.edge a c ∧ G.edge b c ∧ ∀ x, J x → x = a ∨ x = b ∨ x = c := by
  have pa := (reverse_walk p).ends
  obtain ⟨c,h,r⟩ := first_hit (reverse_walk p) n.symm
  have ac : a ≠ c := by rintro rfl; exact G.irr _ h
  have bc : b ≠ c := fun e => g (e.symm ▸ h)
  have k := fun i => m.full (x := i) pa p.ends r.ends.1 n ac bc
  obtain ⟨d,l,w⟩ := first_hit p n
  have db : d ≠ b := by rintro rfl; exact G.irr _ l
  have da : d ≠ a := fun e => g (G.symm (e ▸ l))
  have dc := ((k d w.ends.1).resolve_left da).resolve_left db
  exact ⟨c,h,dc ▸ l,k⟩

theorem covered3.pair (m : covered3 J) (p : Walk G.edge J a b)
    (n : a ≠ b) (g : ¬G.edge a b)
    (u : J x) (v : J y) (xy : x ≠ y) (e : ¬G.edge x y) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨c,ac,bc,k⟩ := m.middle p n g
  have := G.symm ac
  have := G.symm bc
  have := k _ u
  have := k _ v
  grind only

end Xinghan.Joint.SmallControl
