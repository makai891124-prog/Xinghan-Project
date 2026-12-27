import ThirteenBoundaryFlat

/-! 不限制分量大小。按外部二分的连通分量记账。 -/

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

def region (H : Graph V) (J : V → Prop) (h : V → Bool) (a b : V) :=
  Walk H.edge (fun v => ¬J v ∧ h v = h a) a b

theorem region.self (H : Graph V) (h : V → Bool) (off : ¬J a) : region H J h a a :=
  .start ⟨off,rfl⟩

theorem region.join (e : H.edge a b) (p : ¬J a) (q : ¬J b) (k : h a = h b) :
    region H J h a b :=
  (region.self H h p).step (.inl e) ⟨q,k.symm⟩

theorem region.symm (p : region H J h a b) : region H J h b a := by
  unfold region
  rw [p.ends.2]
  exact reverse_walk p

theorem region.trans (p : region H J h a b) (q : region H J h b c) :
    region H J h a c := by
  unfold region at q
  rw [p.ends.2] at q
  exact p.append q

theorem region.same (p : region H J h a b) (v : V) :
    region H J h v a ↔ region H J h v b :=
  ⟨fun k => k.trans p,fun k => k.trans p.symm⟩

noncomputable def pairW (H : Graph V) (J : V → Prop) (h : V → Bool) (x y : V) :=
  between (region H J h x) (region H J h y)

theorem pair_skew (H : Graph V) (J : V → Prop) (h : V → Bool) (x y : V) :
    skew (pairW H J h x y) := Pulse.turn _ _

theorem region.twin (p : region H J h a b) (x y : V) :
    twinRow (pairW H J h x y) a b := by
  intro d
  simp only [pairW,between,p.same x,p.same y]

theorem pair_flat (sub : ∀ i j, G.edge i j → H.edge i j) (J : V → Prop) (h : V → Bool)
    (x y : V) : flatOff G J (pairW H J h x y) :=
  binary_flat (pair_skew _ _ _ _ _) h fun i j e m n g =>
    (region.join (sub i j e) m n g).twin x y

end Xinghan.Joint.Shore
