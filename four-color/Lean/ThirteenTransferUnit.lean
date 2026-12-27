import ThirteenTransferPull

/-! 无重边的收缩在每条像边上只有一个原象，单位边检验和两行界直接下降。 -/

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

theorem pull_unit (q : single G π) (l : G.edge a b) (d : π a ≠ π b)
    (m : G.edge i j) :
    pull π (unitEdge (π a) (π b)) i j = unitEdge a b i j := by
  have f : (π i = π a ∧ π j = π b) ↔ (i = a ∧ j = b) := by
    constructor
    · exact fun k => q _ _ _ _ m l (by rw [k.1,k.2]; exact d) k.1 k.2
    rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  have h : (π j = π a ∧ π i = π b) ↔ (j = a ∧ i = b) := by
    constructor
    · exact fun k => q _ _ _ _ (G.symm m) l (by rw [k.1,k.2]; exact d) k.1 k.2
    rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  unfold pull unitEdge
  rw [propext f,propext h]

theorem contract_simple (p : atlas G fs) (e : G.edge x y)
    (c : carries G H (rename x y)) (u : covers G H (rename x y))
    (q : single G (rename x y)) : atlas H (fs.map (send (rename x y))) := by
  have v : ∀ r ∈ fs.map (send (rename x y)), valid H r := by
    intro r m
    obtain ⟨t,n,rfl⟩ := List.mem_map.mp m
    exact send_ok c (p.ok _ n)
  refine ⟨v,?_,?_⟩
  · intro i j
    by_cases t : H.edge i j
    · obtain ⟨a,b,m,rfl,rfl⟩ := u _ _ t
      have d : rename x y a ≠ rename x y b := fun k => H.irr _ (k ▸ t)
      rw [mass_map]
      refine Nat.le_trans (Nat.le_of_eq (mass_on (g := fun r => (r (unitEdge a b)).natAbs) ?_))
        (p.load a b)
      intro r n
      exact congrArg Int.natAbs ((p.ok r n).on (pull_skew _ (unit_skew _ _)) (unit_skew _ _)
        (fun _ _ w => pull_unit q m d w))
    rw [no_load v t]
    omega
  intro W w bad
  rw [mass_map]
  exact p.find _ (pull_skew _ w) (fun t => bad (descends u e w t))

end Xinghan.Joint.Transfer
