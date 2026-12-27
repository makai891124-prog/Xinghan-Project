import ThirteenTransferSingle

/-! 每个子式仍有有限支撑，并继承两行检验。 -/

namespace Xinghan.Joint.Transfer

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

open Xinghan.Joint.Meetings
open Xinghan.Joint.Crossing (skew)
open Xinghan.Flux (Integrates)
variable {rows : List (List (Edge V))}
open Xinghan.Joint.Cover
open Xinghan.Joint.FillRim (addEdge add_support)
variable {fs ts us : List (functional V)} {f g q : functional V} {I J : fieldOf V} {o : V}
open Xinghan.Joint.Insert
open Xinghan.Joint.Crossing (skip degree_drop)
open Xinghan.Euler (degreeSum neighbors mem_neighbors)
open Xinghan.Joint.Omit
variable {π : V → V}

theorem contract_support (u : Supports G s) (e : G.edge x y) :
    Supports (image G (rename x y)) s := by
  have k (i) (m : i ∈ s) : rename x y i ∈ s := by
    by_cases t : i = x
    · rw [t,rename_at]
      exact (u.2 _ _ e).2
    rwa [rename_off t]
  refine ⟨u.1,?_⟩
  rintro a b ⟨_,i,j,m,rfl,rfl⟩
  exact ⟨k _ (u.2 _ _ m).1,k _ (u.2 _ _ m).2⟩

theorem descend (u : Supports G s) (p : atlas G fs) (m : Minor G H) :
    Supports H s ∧ ∃ ts, atlas H ts := by
  induction m generalizing fs with
  | sub k => exact ⟨⟨u.1,fun _ _ t => u.2 _ _ (k _ _ t)⟩,inherited u p k⟩
  | contract e => exact ⟨contract_support u e,contract u p e⟩
  | trans _ _ h k =>
    obtain ⟨v,ts,q⟩ := h u p
    exact k v q

end Xinghan.Joint.Transfer
