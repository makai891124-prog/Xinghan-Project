import ThirteenPeripheryDeep

/-! 选三个不同的外邻点。这里并未要求到三个点的路径两两不相交。 -/

namespace Xinghan.Joint.Periphery

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

theorem contact.ne (k : contact G S z i) (h : deep G S z) (l : S x) :
    z ≠ i ∧ x ≠ i :=
  ⟨by rintro rfl; exact h.2 k.1,by rintro rfl; exact k.1.1 l⟩

theorem circuit.spare (u : Supports G s) (t : circuit G D) (m : avoids D S) (v₀ : S x)
    (z : V) : ∃ i, i ∈ s ∧ z ≠ i ∧ x ≠ i := by
  obtain ⟨a,h⟩ := t.closed
  have k := t.size
  have ne : D ≠ [] := by rintro rfl; simp at k
  obtain ⟨⟨i,j⟩,e⟩ := List.exists_mem_of_ne_nil _ ne
  have b := Eliminate.travel_uses h i j e
  have f := u.2 _ _ b
  have y : x ≠ i := by rintro rfl; exact m _ (at_source e) v₀
  by_cases q : z = i
  · subst z
    exact ⟨j,f.2,by rintro rfl; exact G.irr _ b,by rintro rfl; exact m _ (arrived h e) v₀⟩
  exact ⟨i,f.1,q,y⟩

theorem three_contacts (u : Supports G s) (r : resilient G s) (h : region G s x S)
    (t : circuit G D) (l : avoids D S) (m : z ∈ s) (k : deep G S z) :
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ contact G S z a ∧ contact G S z b ∧ contact G S z c := by
  obtain ⟨i,_,j,g⟩ := t.spare u l h.root z
  obtain ⟨a,_,p⟩ := get_contact r h m k j j g g
  obtain ⟨w,y⟩ := p.ne k h.root
  obtain ⟨b,⟨e,_⟩,q⟩ := get_contact r h m k w w y y
  obtain ⟨w₁,y₁⟩ := q.ne k h.root
  obtain ⟨c,⟨d,f⟩,v⟩ := get_contact r h m k w w₁ y y₁
  exact ⟨_,_,_,e.symm,f.symm,d.symm,p,q,v⟩

end Xinghan.Joint.Periphery
