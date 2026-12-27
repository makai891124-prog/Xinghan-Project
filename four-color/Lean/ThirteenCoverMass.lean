import ThirteenCoverBook

/-! 整数行读数的计数。把有贡献的项移到表首，不把相同读数的两个位置合并。 -/

namespace Xinghan.Joint.Cover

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

variable {α β : Type} {d e : α} {l₁ l₂ : List α} {f g : α → Nat}

def mass (l : List α) (f : α → Nat) := (l.map f).sum

theorem mass_cons (a : α) (l : List α) (f : α → Nat) :
    mass (a :: l) f = f a + mass l f := by simp [mass]

theorem mass_perm (h : l₁.Perm l₂) (f : α → Nat) : mass l₁ f = mass l₂ f :=
  (h.map f).sum_nat

theorem mass_map (l : List α) (k : α → β) (f : β → Nat) :
    mass (l.map k) f = mass l (fun a => f (k a)) := by simp [mass,Function.comp_def]

theorem mass_on (h : ∀ a ∈ l₁, f a = g a) : mass l₁ f = mass l₁ g :=
  congrArg List.sum (List.map_congr_left h)

theorem mass_single (u : d ∈ l₁) : f d ≤ mass l₁ f := by
  rw [mass_perm (List.perm_cons_erase u),mass_cons]
  omega

theorem mass_pick (t : 0 < mass l₁ f) :
    ∃ a l, l₁.Perm (a::l) ∧ 0 < f a := by
  induction l₁ with
  | nil => exact (Nat.lt_irrefl _ t).elim
  | cons a l ih =>
    rw [mass_cons] at t
    by_cases p : 0 < f a
    · exact ⟨_,_,.refl _,p⟩
    obtain ⟨b,s,k,h⟩ := ih (by omega)
    exact ⟨b,a::s,(k.cons a).trans (.swap _ _ _),h⟩

theorem mass_pair (u : d ∈ l₁) (v : e ∈ l₁) (ne : d ≠ e) :
    f d + f e ≤ mass l₁ f := by
  have p := List.perm_cons_erase u
  have w := (List.mem_cons.mp (p.mem_iff.mp v)).resolve_left ne.symm
  rw [mass_perm p,mass_cons]
  exact Nat.add_le_add_left (mass_single w) _

theorem distinct_of_map {k : α → β} (n : (l₁.map k).Nodup) : l₁.Nodup := by
  induction l₁ with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at n
    exact List.nodup_cons.mpr ⟨fun t => n.1 (List.mem_map.mpr ⟨a,t,rfl⟩),ih n.2⟩

end Xinghan.Joint.Cover
