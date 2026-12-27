import ThirteenCollapsePack

/-! 两片区域之间存在实边，它们的根在同一张子式图中也由实边相接。 -/

namespace Xinghan.Joint.Collapse

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery

variable {π : V → V} {L₀ : List (V × (V → Prop))}

variable {S₁ S₂ S₃ S₄ : V → Prop}

def adjoining (G : Graph V) (S T : V → Prop) := ∃ i j, S i ∧ T j ∧ G.edge i j

theorem adjoining.symm (h : adjoining G S T) : adjoining G T S := by
  obtain ⟨i,j,a,b,e⟩ := h
  exact ⟨_,_,b,a,G.symm e⟩

theorem adjoining.grow (h : adjoining G S T) (k : ∀ i, S i → U i) : adjoining G U T := by
  obtain ⟨i,j,a,b,e⟩ := h
  exact ⟨_,_,k _ a,b,e⟩

theorem disjoint.ne (d : disjoint S T) (p : rooted G S a) (q : rooted G T b) : a ≠ b :=
  fun e => d _ p.1 (e.symm ▸ q.1)

theorem packed.link (t : packed L₀ π) (k : carries G H π) (m : (a,S) ∈ L₀)
    (n : (b,T) ∈ L₀) (d : a ≠ b) (h : adjoining G S T) : H.edge a b := by
  obtain ⟨i,j,p,q,e⟩ := h
  have y : π i = a := t.in_set _ m _ p
  have z : π j = b := t.in_set _ n _ q
  rw [←y,←z]
  exact k _ _ e (by rwa [y,z])

def clearOf (U S₁ S₂ S₃ S₄ : V → Prop) :=
  disjoint U S₁ ∧ disjoint U S₂ ∧ disjoint U S₃ ∧ disjoint U S₄

def fourParts (S₁ S₂ S₃ S₄ : V → Prop) :=
  disjoint S₁ S₂ ∧ disjoint S₁ S₃ ∧ disjoint S₁ S₄ ∧
    disjoint S₂ S₃ ∧ disjoint S₂ S₄ ∧ disjoint S₃ S₄

end Xinghan.Joint.Collapse
