import ThirteenRankPoint

/-! 同一张表按行求和与按实边求和相同。三点或四点的下界只计不重复的点。 -/

namespace Xinghan.Joint.Rank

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
open Xinghan.Joint.Transfer

variable {α β : Type}

theorem mass_add (l : List α) (f g : α → Nat) :
    mass l (fun a => f a + g a) = mass l f + mass l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [mass_cons,mass_cons,mass_cons,ih]; omega

theorem transpose (s : List α) (l : List β) (f : α → β → Nat) :
    mass s (fun i => mass l (f i)) = mass l (fun j => mass s (fun i => f i j)) := by
  induction s with
  | nil =>
    exact Eq.symm (empty_mass (fun _ _ => rfl))
  | cons i s ih =>
    rw [mass_cons,ih]
    symm
    simp only [mass_cons]
    exact mass_add _ _ _

theorem mass_le {s : List α} {c d : α → Nat} (h : ∀ i ∈ s, c i ≤ d i) :
    mass s c ≤ mass s d := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s ih =>
    rw [mass_cons,mass_cons]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih fun _ m => h _ (List.mem_cons_of_mem _ m))

theorem mass_cap {s : List α} {c : α → Nat} (h : ∀ i ∈ s, c i ≤ 2) :
    mass s c ≤ 2 * s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s ih =>
    have p := ih fun _ m => h _ (List.mem_cons_of_mem _ m)
    have q := h _ List.mem_cons_self
    rw [mass_cons,List.length_cons]
    omega

theorem mass_part {s l : List α} (n : l.Nodup) (k : l ⊆ s) (c : α → Nat) :
    mass l c ≤ mass s c := by
  induction l generalizing s with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    have e := List.nodup_cons.mp n
    have v := k List.mem_cons_self
    rw [mass_perm (List.perm_cons_erase v),mass_cons,mass_cons]
    refine Nat.add_le_add_left (ih e.2 ?_) _
    intro j p
    have d : j ≠ i := by rintro rfl; exact e.1 p
    exact (List.mem_erase_of_ne d).mpr (k (List.mem_cons_of_mem _ p))

end Xinghan.Joint.Rank
