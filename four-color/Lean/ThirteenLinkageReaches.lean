import ThirteenLinkageCoherent

/-! 在所选层上的非零边界量必须成对出现。 -/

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

def reaches (fs : List (Face V)) (D₀ : Face V → Prop) (x : V) :=
  ∃ y, flow ((Support.take fs D₀).flatMap sides) x y ≠ 0

theorem reaches.another (p : flow (fs.flatMap sides) x y ≠ 0) :
    ∃ z, z ≠ y ∧ flow (fs.flatMap sides) x z ≠ 0 := by
  have xy : x ≠ y := fun e => p (e ▸ (flow_skew _).diag _)
  apply Classical.byContradiction
  intro no
  have s : ∀ i j, i = x → ¬j = x → flow (fs.flatMap sides) i j ≠ 0 → i = x ∧ j = y := by
    rintro _ j rfl _ h
    exact ⟨rfl,Classical.byContradiction fun n => no ⟨j,n,h⟩⟩
  have m := out_single (K := fun i => i = x) rfl xy.symm s
  exact p (m.symm.trans (circulation _ _))

theorem coherent.starts (q : coherent fs A D₀) (m : minimalFlow fs)
    (ok : ∀ t ∈ fs, realFace G t) (f : forest G (fun i => ¬A i))
    (h : t ∈ fs) (r : D₀ t) : ∃ x, A x ∧ reaches fs D₀ x := by
  apply Classical.byContradiction
  intro no
  exact q.empty m ok f (fun x y a => Classical.byContradiction
    fun n => no ⟨x,a,y,n⟩) _ h r

theorem coherent.against (q : coherent fs A D₀) (a : A x)
    (g : flow ((Support.take fs D₀).flatMap sides) x y ≠ 0)
    (h : flow ((Support.take fs (fun t => ¬D₀ t)).flatMap sides) x y ≠ 0) : False := by
  obtain ⟨t,h',u⟩ := nonzero_uses g
  obtain ⟨r,g',l⟩ := nonzero_uses h
  obtain ⟨m,d⟩ := belongs.mp h'
  obtain ⟨n,c⟩ := belongs.mp g'
  exact c (q _ m d _ _ a u _ n l)

end Xinghan.Joint.Linkage
