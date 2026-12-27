import ThirteenFillRimTwo

/-! 先选一点及其两个邻点，再留下另外两点。只做无重复表的排列。 -/

namespace Xinghan.Joint.FillRim

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Surgery Xinghan.Joint.Eliminate
open Xinghan.Shadow (Seat)
open Xinghan.Ten (border)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

theorem unpack_five (l : s.length = 5) (p : a ∈ s) (q : b ∈ s)
    (r : c ∈ s) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ d e, s.Perm [a,b,c,d,e] := by
  have h := List.perm_cons_erase p
  have t := List.perm_cons_erase (show b ∈ s.erase a from (List.mem_erase_of_ne ab.symm).mpr q)
  have u := List.perm_cons_erase (show c ∈ (s.erase a).erase b from
    (List.mem_erase_of_ne bc.symm).mpr ((List.mem_erase_of_ne ac.symm).mpr r))
  have g := h.trans ((t.trans (u.cons b)).cons a)
  generalize ((s.erase a).erase b).erase c = f at g
  have x := g.length_eq
  rw [l] at x
  match f with
  | [d,e] => exact ⟨d,e,g⟩
  | [] => simp at x
  | [_] => simp at x
  | _ :: _ :: _ :: _ => simp at x

theorem arrange (t : twoAround G v) (r : Rim G v s) (l : s.length = 5) :
    ∃ p q t₀ d e, s.Perm [p,q,t₀,d,e] ∧ G.edge p q ∧ G.edge p t₀ ∧
      ∀ i, G.edge v i → G.edge p i → i = q ∨ i = t₀ := by
  obtain ⟨p,f⟩ := List.exists_mem_of_ne_nil s (by rintro rfl; contradiction)
  obtain ⟨q,t₀,h,o,u,w,z,c⟩ := t p ((r.2 p).mp f)
  have pq : p ≠ q := by rintro rfl; exact G.irr _ w
  have pt : p ≠ t₀ := by rintro rfl; exact G.irr _ z
  obtain ⟨d,e,n⟩ := unpack_five l f ((r.2 _).mpr o) ((r.2 _).mpr u) pq pt h
  exact ⟨_,_,_,_,_,n,w,z,c⟩

end Xinghan.Joint.FillRim
