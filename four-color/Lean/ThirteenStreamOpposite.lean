import ThirteenStreamZero

/-! 去掉另一端后产生的缺口等于两端共面的第三点贡献，交换两端时逐面反号。 -/

namespace Xinghan.Joint.Stream

open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

noncomputable def tip (y : V) (K : V → Prop) (a b : V) := gate y K (a,b)

theorem tip_eq (K : V → Prop) (y : V) :
    apart y (diff K) = fun a b => diff (fun i => K i ∧ i ≠ y) a b + tip y K a b := by
  funext a b
  unfold apart diff tip gate unitOf
  grind only

theorem tip_cancel (x y : V) (K : V → Prop) (t : Face V) :
    total (around x t) (tip y K) + total (around y t) (tip x K) = 0 := by
  obtain ⟨a,b,c⟩ := t
  simp only [around,total_append,trace_sum,tip,gate]
  grind only

theorem link_cancel (x y : V) (K : V → Prop) (fs : List (Face V)) :
    total (linkTable fs x) (tip y K) + total (linkTable fs y) (tip x K) = 0 := by
  induction fs with
  | nil => rfl
  | cons t d ih =>
    simp only [table_cons,total_append]
    have n := tip_cancel x y K t
    omega

theorem shore_out (surf : Surface G.edge Y fs) (no : ∀ i, Y i ≠ x)
    (K : V → Prop) (y : V) : out (shore fs x y) K = total (linkTable fs x) (tip y K) := by
  rw [out,shore,drop_total,tip_eq,total_add,←out,at_zero surf no,Int.zero_add]

theorem shore_cancel (surf : Surface G.edge Y fs) (nx : ∀ i, Y i ≠ x)
    (ny : ∀ i, Y i ≠ y) (K : V → Prop) :
    out (shore fs x y) K + out (shore fs y x) K = 0 := by
  rw [shore_out surf nx,shore_out surf ny,link_cancel]

theorem shore_single (surf : Surface (cut G v).edge Y fs) (nx : ∀ i, Y i ≠ x)
    (h : ∀ a, (cut G v).edge x a → (cut G v).edge y a → ¬ K a) :
    out (shore fs x y) K = 0 := by
  rw [shore_out surf nx]
  refine Eq.trans ?_ (total_zero (linkTable fs x))
  apply total_on
  intro i j m
  obtain ⟨xi,ij,jx⟩ := edges_of_cyclic surf (mem_table.mp m)
  unfold tip gate
  by_cases u : i = y
  · subst i
    have no := h j ((cut G v).symm jx) ij
    have ne : j ≠ y := by rintro rfl; exact (cut G v).irr _ ij
    simp [no,unitOf,ne]
  by_cases v : j = y
  · subst j
    have no := h i xi ((cut G v).symm ij)
    simp [no,unitOf,u]
  simp [u,v]

end Xinghan.Joint.Stream
