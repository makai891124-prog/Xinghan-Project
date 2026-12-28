import FourteenCancellationResult

/-! 在支撑表内平移全部二值场。表外的值不参与，也不能重复计数。 -/

namespace Xinghan.Joint.IndependentFields

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

variable {r u : V → Bool}


theorem reindex {L : List X} (nd : L.Nodup) {T : X → X} (back : ∀ x, T (T x) = x)
    (ok : ∀ x ∈ L, T x ∈ L) (f : X → Int) :
    acc L (fun x => f (T x)) = acc L f := by
  have d : (L.map T).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ nd
    intro x y h e
    exact h ((back x).symm.trans ((congrArg T e).trans (back y)))
  have u : (L.map T).Perm L := by
    apply (List.perm_ext_iff_of_nodup d nd).mpr
    intro y
    rw [List.mem_map]
    constructor
    · rintro ⟨x,m,rfl⟩
      exact ok x m
    · exact fun m => ⟨T y,ok y m,back y⟩
  simpa only [acc,List.map_map,Function.comp_def] using Moments.sum_eq (u.map f)

theorem member : p ∈ switchCube s ↔ ∀ x, x ∉ s → p x = false := by
  refine ⟨fun u _ h => cube_off u h,fun h => ?_⟩
  obtain ⟨q,m,a⟩ := cube_matches s p
  have w : p = q := by
    funext x
    by_cases u : x ∈ s
    · exact (a x u).symm
    exact (h x u).trans (cube_off m u).symm
  exact w.symm ▸ m

def shift (q t : V → Bool) (x : V) := t x ^^ q x

theorem translate (nd : s.Nodup) (m : q ∈ switchCube s) (F : (V → Bool) → Int) :
    acc (switchCube s) (fun t => F (shift q t)) = acc (switchCube s) F := by
  refine reindex (Xinghan.Fixed.cube_nodup nd) (T := shift q) ?_ ?_ F
  · intro t
    funext x
    simp [shift]
  · intro t n
    apply member.mpr
    intro x h
    simp [shift,cube_off m h,cube_off n h]

theorem known (m : q ∈ switchCube s) (n : t ∈ switchCube s)
    (h : ∀ x ∈ s, q x = t x) : q = t := by
  funext x
  by_cases u : x ∈ s
  · exact h _ u
  rw [cube_off m u,cube_off n u]

end Xinghan.Joint.IndependentFields
