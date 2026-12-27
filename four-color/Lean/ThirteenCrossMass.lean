import ThirteenCrossTree

/-! 同色边收缩只合并异色公共邻点造成的重边。计数不需要在原图中指定面。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

def band (G : Graph V) (h : V → Bool) : Graph V where
  edge x y := G.edge x y ∧ h x ≠ h y
  symm e := ⟨G.symm e.1,e.2.symm⟩
  irr _ e := e.2 rfl

noncomputable def mass (G : Graph V) (h : V → Bool) (s : List V) :=
  degreeSum (band G h).edge s

def bound (G : Graph V) (h : V → Bool) (s : List V) :=
  mass G h s + 8 ≤ 4 * s.length

theorem three_budget (G : Graph V) (h : V → Bool) (eq : s.length = 3) :
    bound G h s := by
  match s with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at eq
  | [a,b,c] =>
    unfold bound mass
    rw [degreeSum_cons,degreeSum_cons,degreeSum_cons,degree_cons,degree_cons,degree_cons]
    have none (x : V) : (neighbors (band G h).edge [] x).length = 0 := rfl
    rw [none,none,none]
    have zero : degreeSum (band G h).edge [] = 0 := rfl
    rw [zero]
    simp only [band,List.length_cons,List.length_nil]
    have q : h a = h b ∨ h a = h c ∨ h b = h c := by
      cases h a <;> cases h b <;> cases h c <;> simp
    grind only

theorem mass_shrink [DecidableEq V] (sup : Supports G s) (e : G.edge x y)
    (same : h x = h y) :
    mass G h s = mass (image G (rename x y)) h (s.erase x) +
      2 * (overlap (band G h) x y ((s.erase x).erase y)).length := by
  have xy : x ≠ y := by rintro rfl; exact G.irr _ e
  let r := (s.erase x).erase y
  let P := band G h
  let Q := band (image G (rename x y)) h
  have hy : y ∈ s.erase x := (List.mem_erase_of_ne xy.symm).mpr (sup.2 _ _ e).2
  have perm : (s.erase x).Perm (y :: r) := List.perm_cons_erase hy
  have perm' : s.Perm (x :: y :: r) :=
    (List.perm_cons_erase (sup.2 _ _ e).1).trans (perm.cons x)
  have awayX : ∀ z ∈ r, z ≠ x := by
    intro z hz eq
    subst z
    exact sup.1.not_mem_erase (List.mem_of_mem_erase hz)
  have awayY : ∀ z ∈ r, z ≠ y := by
    intro z hz eq
    subst z
    exact (sup.1.erase x).not_mem_erase hz
  have common : degreeSum Q.edge r = degreeSum P.edge r :=
    degreeSum_congr (fun u w hu hw =>
      and_congr (contracted_outside (awayX u hu) (awayY u hu) (awayX w hw) (awayY w hw)) Iff.rfl)
  have inc : (neighbors P.edge r x).length + (neighbors P.edge r y).length =
      (neighbors Q.edge r y).length + (overlap P x y r).length := by
    apply count_union
    intro z hz
    change ((image G (rename x y)).edge y z ∧ h y ≠ h z) ↔
      (G.edge x z ∧ h x ≠ h z) ∨ (G.edge y z ∧ h y ≠ h z)
    rw [contracted_at xy (awayX z hz) (awayY z hz),same]
    grind only
  have off : ¬P.edge x y := fun p => p.2 same
  change degreeSum P.edge s = degreeSum Q.edge (s.erase x) + 2 * (overlap P x y r).length
  rw [degreeSum_perm P perm',degreeSum_perm Q perm,degreeSum_cons P x,
    degreeSum_cons P y,degreeSum_cons Q y,degree_cons P.edge y x,ite_eq_right off,common]
  omega

end Xinghan.Joint.Crossing
