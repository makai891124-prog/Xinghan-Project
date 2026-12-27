import ThirteenMeetingsPart

/-! 三块一起收缩后，不经过公共两端或指定第三片的路径仍保留这种避让。 -/

namespace Xinghan.Joint.Meetings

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

def row (x y : V) (D E F : List (Edge V)) (a b c : V) :=
  [(a,restOf D x y),(b,restOf E x y),(c,restOf F x y)]

variable {π : V → V}

theorem secure (k : packed (row x y D E F a b c) π)
    (a₀ : restOf D x y a) (b₀ : restOf E x y b) (c₀ : restOf F x y c)
    (m : i ≠ x) (n : i ≠ y) : π i ≠ x ∧ π i ≠ y := by
  by_cases p : ∃ t ∈ row x y D E F a b c, t.2 i
  · obtain ⟨t,p,q⟩ := p
    rw [k.in_set t p _ q]
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl|rfl
    · exact a₀.2
    · exact b₀.2
    exact c₀.2
  rw [k.outside _ (fun t h l => p ⟨_,h,l⟩)]
  exact ⟨m,n⟩

theorem fixed_ends (k : packed (row x y D E F a b c) π) : π x = x ∧ π y = y := by
  constructor <;> apply k.outside <;> intro t m <;>
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at m <;>
    rcases m with rfl|rfl|rfl <;> simp [restOf]

theorem outside_fibre (k : packed (row x y D E F a b c) π)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (a₀ : restOf D x y a) (b₀ : restOf E x y b) (c₀ : restOf F x y c) :
    (π i = a → restOf D x y i) ∧ (π i = b → restOf E x y i) ∧
      (π i = c → restOf F x y i) := by
  by_cases p : ∃ t ∈ row x y D E F a b c, t.2 i
  · obtain ⟨t,p,q⟩ := p
    rw [k.in_set t p _ q]
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl|rfl <;> simp [ab,ac,bc,ab.symm,ac.symm,bc.symm] <;> exact q
  rw [k.outside _ (fun t h l => p ⟨_,h,l⟩)]
  exact ⟨fun e => e.symm ▸ a₀,fun e => e.symm ▸ b₀,fun e => e.symm ▸ c₀⟩

end Xinghan.Joint.Meetings
