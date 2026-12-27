import ThirteenBoundaryThree

/-! 外部连通块内从根出发可保持在同一块。相邻两块被三个内点共用时必有分隔。 -/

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

theorem region.stay (r : region G J h a b) : Walk G.edge (region G J h a) a b :=
  Fixed.stay_inside r fun _ p => p

theorem region.miss (r : region G J h a b) : ¬J b := r.ends.1

theorem region.disjoint (n : h a ≠ h b) (r : region G J h a d) (s : region G J h b d) :
    False := n (r.ends.2.symm.trans s.ends.2)

def both (H : Graph V) (J : V → Prop) (h : V → Bool) (x y a : V) :=
  J a ∧ arm H (region H J h x) a x ∧ arm H (region H J h y) a y

theorem both.of_edges (m : J a) (e : H.edge a b) (f : H.edge a c)
    (p : region H J h x b) (q : region H J h y c) : both H J h x y a :=
  ⟨m,⟨b,e,p.stay⟩,⟨c,f,q.stay⟩⟩

theorem both.separate (pl : Planar H) (e : H.edge x y) (n : h x ≠ h y)
    (u₀ : both H J h x y a) (v₀ : both H J h x y b) (w₀ : both H J h x y c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : separates H J a b c :=
  three_links pl e (fun _ => region.miss) (fun _ => region.miss)
    (fun _ g f => region.disjoint n g f) u₀.2.1 v₀.2.1 w₀.2.1 u₀.2.2 v₀.2.2 w₀.2.2
    ab ac bc

def unbroken (G : Graph V) (J : V → Prop) :=
  ∀ a b c, J a → J b → J c → a ≠ c → b ≠ c → avoids G J a b c

theorem unbroken.unique (pl : Planar H) (e : H.edge x y) (n : h x ≠ h y)
    (safe : unbroken H J) (a₀ : both H J h x y a)
    (b₀ : both H J h x y b) (c₀ : both H J h x y c) (ab : a ≠ b) (ac : a ≠ c) :
    b = c := by
  apply Classical.byContradiction
  intro bc
  rcases both.separate pl e n a₀ b₀ c₀ ab ac bc with p|p|p
  · exact p (safe _ _ _ a₀.1 b₀.1 c₀.1 ac bc)
  · exact p (safe _ _ _ b₀.1 c₀.1 a₀.1 ab.symm ac.symm)
  exact p (safe _ _ _ a₀.1 c₀.1 b₀.1 ab (Ne.symm bc))

end Xinghan.Joint.Shore
