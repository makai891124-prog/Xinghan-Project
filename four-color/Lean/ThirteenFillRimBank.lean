import ThirteenFillRimSurface

/-! 若避开两个点时分成不同的连通分量，临界性已排除单点分离，所以每个分量都能碰到这两个点。 -/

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

def basin (G : Graph V) (a b x i : V) :=
  Walk G.edge (fun z => z ≠ a ∧ z ≠ b) x i

def road (G : Graph V) (a b x i : V) := basin G a b x i ∨ i = a ∨ i = b

theorem basin_swap (G : Graph V) (a b x i : V) :
    basin G a b x i ↔ basin G b a x i :=
  ⟨fun p => Fixed.stay_inside p fun _ k => And.symm k.ends,
   fun p => Fixed.stay_inside p fun _ k => And.symm k.ends⟩

theorem first_bank (p : Walk G.edge (fun i => i ≠ b) x y) (m : x ≠ a) :
    basin G a b x y ∨ ∃ i, basin G a b x i ∧ G.edge i a := by
  induction p with
  | start h => exact .inl (.start ⟨m,h⟩)
  | @step i j _ e j₀ ih =>
    rcases ih with k|k
    · by_cases l : j = a
      · subst j
        exact .inr ⟨_,k,undirect e⟩
      exact .inl (.step k e ⟨l,j₀⟩)
    exact .inr k

theorem contact_bank (h : Critical G s) (m : x ∈ s) (n : y ∈ s)
    (xa : x ≠ a) (xb : x ≠ b) (yb : y ≠ b) (u : ¬basin G a b x y) :
    ∃ i, basin G a b x i ∧ G.edge i a := by
  have k : ∀ i j, i = b → j = b → i ≠ j → G.edge i j := by grind only
  exact (first_bank (h.avoiding_clique (K := fun i => i = b) k m n xb yb) xa).resolve_left u

theorem bank_road (h : Critical G s) (m : x ∈ s) (n : y ∈ s)
    (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) (u : ¬basin G a b x y) :
    a ∈ s ∧ b ∈ s ∧ Walk G.edge (road G a b x) a b := by
  obtain ⟨i,p,e⟩ := contact_bank h m n xa xb yb u
  obtain ⟨j,q,f⟩ := contact_bank h m n xb xa ya (fun l => u ((basin_swap _ _ _ _ _).mpr l))
  have r {z} (k : basin G a b x z) : Walk G.edge (road G a b x) x z :=
    Fixed.stay_inside k fun _ d => .inl d
  have left := (r p).step (.inl e) (.inr (.inl rfl))
  have right := (r ((basin_swap _ _ _ _ _).mpr q)).step (.inl f) (.inr (.inr rfl))
  exact ⟨(h.supp.2 _ _ e).2,(h.supp.2 _ _ f).2,(reverse_walk left).append right⟩

end Xinghan.Joint.FillRim
