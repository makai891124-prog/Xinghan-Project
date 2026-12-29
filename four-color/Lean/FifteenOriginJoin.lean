import FifteenOriginChains

/-!
多条路线各自自洽和合起来仍自洽是两个要求。即使每条都是一步去一步返，也可能对同一段长短给出不同记录。
-/
namespace Xinghan.Marked.Moving

open Compass

variable {S T : Type} {a : T → Nat → S} {n : T → Nat} {u v : T → Nat → Int}
variable {A : S → S → Prop}

def steps (a : T → Nat → S) (n : T → Nat) (u : T → Nat → Int) (i j : S) (d : Int) :=
  ∃ t k, k < n t ∧ a t k=i ∧ a t (k+1)=j ∧ u t k=d

def AllFit (a : T → Nat → S) (n : T → Nat) (u : T → Nat → Int) (x : S → Int) :=
  ∀ t, Fits (a t) (u t) (n t) x

theorem gather {x : S → Int} : AllFit a n u x ↔ Coords (steps a n u) x := by
  constructor
  · rintro h _ _ _ ⟨t,k,m,rfl,rfl,rfl⟩; exact h t k m
  exact fun h t k m => h _ _ _ ⟨t,k,m,rfl,rfl,rfl⟩

theorem glue : (∃ x, AllFit a n u x) ↔ ExactRoutes (steps a n u) := by
  simp only [gather,one_space]

theorem glue_plane :
    (∃ x y, AllFit a n u x ∧ AllFit a n v y) ↔
    ExactRoutes (steps a n u) ∧ ExactRoutes (steps a n v) := by
  rw [← glue,← glue]
  exact ⟨fun ⟨x,y,h,k⟩ => ⟨⟨x,h⟩,⟨y,k⟩⟩,
         fun ⟨⟨x,h⟩,⟨y,k⟩⟩ => ⟨x,y,h,k⟩⟩

def thereBack (_ : Bool) := back
def twice (_ : Bool) := 2
def changed (t : Bool) (i : Nat) : Int :=
  (if t then 2 else 1)*(if i=0 then 1 else -1)

theorem separate_records :
    (∀ t, Agrees (thereBack t) (changed t) (twice t)) ∧
    ¬ExactRoutes (steps thereBack twice changed) := by
  constructor
  · intro t
    apply reconstruct.mp
    refine ⟨fun b => if b then (if t then 2 else 1) else 0,?_⟩
    intro i s
    have z : i=0 ∨ i=1 := by unfold twice at s; omega
    rcases z with rfl|rfl <;> cases t <;> rfl
  rw [← glue]
  rintro ⟨x,t⟩
  have k : x true - x false = 2 := t true 0 (by decide)
  have m : x true - x false = 1 := t false 0 (by decide)
  omega

end Xinghan.Marked.Moving
