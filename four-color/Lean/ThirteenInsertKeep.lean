import ThirteenInsertSignal

/-! 沿非分离圈补一条弦，同时保持每边至多两次和每次故障至少两行。 -/

namespace Xinghan.Joint.Insert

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

theorem add_travel (k : Travel G.edge a b A) (x y : V) :
    Travel (addEdge G x y).edge a b A := by
  induction k with
  | here => exact .here _
  | next t _ ih => exact .next (.inl t) ih

theorem keep (t : peripheral G s (A ++ B)) (k : Travel G.edge x y A)
    (l : Travel G.edge y x B) (e : ¬G.edge x y) (d : x ≠ y)
    (z : atlas G (total (A ++ B) :: fs)) :
    atlas (addEdge G x y) (total ((y,x)::A) :: total ((x,y)::B) :: fs) := by
  have old : ∀ r ∈ fs, valid G r := fun _ m => z.ok _ (List.mem_cons_of_mem _ m)
  have edge : (addEdge G x y).edge x y := .inr ⟨d,.inl rfl,.inr rfl⟩
  constructor
  · intro f m
    simp only [List.mem_cons] at m
    rcases m with rfl|rfl|m
    · exact travel_valid (.next ((addEdge G x y).symm edge) (add_travel k _ _))
    · exact travel_valid (.next edge (add_travel l _ _))
    exact enlarge (fun _ _ f => .inl f) (old f m)
  · intro i j
    rw [mass_cons,mass_cons,←Nat.add_assoc]
    by_cases m : G.edge i j
    · rw [compare_old t m e]
      have b := z.load i j
      rwa [mass_cons] at b
    rw [no_load old m]
    have a := new_edge_load k m
    have b := new_edge_load l m
    omega
  intro W p bad
  rw [mass_cons,mass_cons,←Nat.add_assoc]
  by_cases w : Integrates G.edge W
  · obtain ⟨a,b⟩ := marked_new k l p w bad
    rw [a,b]
    omega
  have q := z.find _ p w
  rw [mass_cons] at q
  have eq : total (A ++ B) W = total ((y,x)::A) W + total ((x,y)::B) W := by
    rw [total_append,total_cons,total_cons,p y x]
    omega
  rw [eq] at q
  exact Nat.le_trans q (Nat.add_le_add_right (signal_sum _ _) _)

end Xinghan.Joint.Insert
