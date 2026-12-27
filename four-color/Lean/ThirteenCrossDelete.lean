import ThirteenCrossRoots

/-! 删去指定的无向边，跨组边的双计数恰减二。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

open Xinghan.Shadow (Seat Ink next raw Chart)
open Xinghan.Shadow.Seat
open Xinghan.Fixed (Wheel Good)
open Xinghan.Kempe (Color Link Two)
open Xinghan.BitFiber (mask)
variable {Y : Seat → V} {f : Ink → Color} {d₁ d₂ : V → Color}

open Xinghan.Shadow.Ink
variable {I J M N : Graph V} {b₀ c₀ : Color}
def skip (G : Graph V) (x y : V) : Graph V where
  edge a b := G.edge a b ∧ ¬ (a = x ∧ b = y) ∧ ¬ (a = y ∧ b = x)
  symm e := ⟨G.symm e.1,fun k => e.2.2 k.symm,fun k => e.2.1 k.symm⟩
  irr _ e := G.irr _ e.1

theorem degree_drop (sup : Supports G s) (e : G.edge x y) :
    degreeSum G.edge s = degreeSum (skip G x y).edge s + 2 := by
  let H := skip G x y
  have xy : x ≠ y := by rintro rfl; exact G.irr _ e
  let t := (s.erase x).erase y
  have hy : y ∈ s.erase x := (List.mem_erase_of_ne xy.symm).mpr (sup.2 _ _ e).2
  have perm : s.Perm (x :: y :: t) :=
    (List.perm_cons_erase (sup.2 _ _ e).1).trans ((List.perm_cons_erase hy).cons x)
  have away (z : V) (hz : z ∈ t) : z ≠ x ∧ z ≠ y :=
    ⟨fun k => sup.1.not_mem_erase (k ▸ List.mem_of_mem_erase hz),
      fun k => (sup.1.erase x).not_mem_erase (k ▸ hz)⟩
  have eq (i j : V) (m : j ∈ t) : G.edge i j ↔ H.edge i j :=
    ⟨fun a => ⟨a,fun p => (away j m).2 p.2,fun p => (away j m).1 p.2⟩,fun a => a.1⟩
  have keep : degreeSum G.edge t = degreeSum H.edge t :=
    degreeSum_congr (fun i j _ m => eq _ _ m)
  have rest (i) : neighbors G.edge t i = neighbors H.edge t i := by
    apply List.filter_congr
    intro j m
    simp [eq i j m]
  have no : ¬H.edge x y := fun a => a.2.1 ⟨rfl,rfl⟩
  change degreeSum G.edge s = degreeSum H.edge s + 2
  rw [degreeSum_perm _ perm,degreeSum_perm H perm,
    degreeSum_cons,degreeSum_cons,degreeSum_cons H,degreeSum_cons H,degree_cons G.edge y x,
    degree_cons H.edge y x,ite_eq_left e,ite_eq_right no,keep,rest x,rest y]
  omega

theorem mass_drop (sup : Supports G s) (e : G.edge x y) (d : h x ≠ h y) :
    mass G h s = mass (skip G x y) h s + 2 := by
  have sub : Supports (band G h) s := ⟨sup.1,fun _ _ e => sup.2 _ _ e.1⟩
  unfold mass
  rw [degree_drop sub (x := x) (y := y) ⟨e,d⟩]
  apply congrArg (· + 2)
  apply degreeSum_congr
  intro i j _ _
  simp only [band,skip]
  grind only

end Xinghan.Joint.Crossing
