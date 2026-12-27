import ThirteenSurgeryBranch

/-! 切开三个角，取每个回应点一侧的三条接线。 -/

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

theorem fan.disjoint (p : legs G A x a b) (q : legs G B y a b)
    (g : legs G K z a b) (pl : Planar G) (xy : G.edge x y) (yz : G.edge y z)
    (zx : G.edge z x) (ab : a ≠ b)
    (d : separateSets A B) (f : separateSets A K) (r : separateSets B K) :
    separateSets (fan G A B K x y z a) (fan G A B K x y z b) := by
  rintro i (u|u|u) (v|v|v)
  · exact p.no_mix q g pl yz (G.symm xy) zx ab d f r _ u v
  · exact p.no_across q ab d _ u v
  · exact p.no_across g ab f _ u v
  · exact q.no_across p ab d.symm _ u v
  · exact q.no_mix g p pl zx (G.symm yz) xy ab r d.symm f.symm _ u v
  · exact q.no_across g ab r _ u v
  · exact g.no_across p ab f.symm _ u v
  · exact g.no_across q ab r.symm _ u v
  exact g.no_mix p q pl xy (G.symm zx) yz ab f.symm r.symm d _ u v

structure tripod (G : Graph V) (A : V → Prop) (a x y z : V) : Prop where
  nx : ¬A x
  ny : ¬A y
  nz : ¬A z
  ax : arm G A x a
  ay : arm G A y a
  az : arm G A z a

theorem widen (w : arm G A x a) (s : ∀ i, A i → B i) : arm G B x a := by
  obtain ⟨t,e,v⟩ := w
  exact ⟨t,e,Fixed.stay_inside v fun _ h => s _ h.ends⟩

theorem legs.out (_p : legs G A x a b) (q : legs G B y a b)
    (d : separateSets A B) : ¬branch G A x a y := by
  intro v
  exact v.near.1.elim (fun i => d _ i q.base) (fun i => q.left (i ▸ q.base))

theorem fan.tri (p : legs G A x a b) (q : legs G B y a b) (g : legs G K z a b)
    (d : separateSets A B) (f : separateSets A K) (r : separateSets B K) :
    tripod G (fan G A B K x y z a) a x y z := by
  have ax : a ≠ x := fun h => p.left (h.symm ▸ p.base)
  have ay : a ≠ y := fun h => q.left (h.symm ▸ q.base)
  have az : a ≠ z := fun h => g.left (h.symm ▸ g.base)
  refine ⟨?_,?_,?_,widen (branch.to_arm p.fst ax) (fun _ => Or.inl),
    widen (branch.to_arm q.fst ay) (fun _ h => Or.inr (.inl h)),
    widen (branch.to_arm g.fst az) (fun _ h => Or.inr (.inr h))⟩
  · exact fun h => h.elim (fun t => t.near.2 rfl)
      (fun t => t.elim (q.out p d.symm) (g.out p f.symm))
  · exact fun h => h.elim (p.out q d)
      (fun t => t.elim (fun t => t.near.2 rfl) (g.out q r.symm))
  exact fun h => h.elim (p.out g f)
    (fun t => t.elim (q.out g r) (fun t => t.near.2 rfl))
end Xinghan.Joint.Surgery
