import TreeEdgeBlock

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

variable {L M N A B C : Shape} {I J K H : Prop}

/-- One associativity move at the block level. The three corresponding
    subtrees can each be different on the two sides. -/
lemma turn_room (h : p ≠ q) (g : x ≠ y) (k : guardAt p q x y True False) :
    ∃ z w : Hue, z ≠ x ∧ z ≠ y ∧ z ≠ p ∧ w ≠ p ∧ w ≠ q ∧ w ≠ y ∧ z ≠ w := by
  obtain ⟨z,i,j,u⟩ := Kempe.three_miss x y p
  obtain ⟨w,v,m,n⟩ := Kempe.three_miss p q y
  by_cases s : z = w
  · subst w
    by_cases e : x = q
    · subst q
      have f : y = p := by unfold guardAt at k; tauto
      obtain ⟨w,a,b,c⟩ := Kempe.three_miss p x z
      exact ⟨z,w,i,j,u,a,b,f.symm ▸ a,c.symm⟩
    by_cases b : x = p
    · obtain ⟨w,a,d,c⟩ := Kempe.three_miss p y z
      exact ⟨w,z,b.symm ▸ a,d,a,v,m,n,c⟩
    exact ⟨z,x,i,j,u,b,e,g,i⟩
  exact ⟨z,w,i,j,u,v,m,n,s⟩

theorem secure_turn {R S : Prop} (a : secure L A I J) (b : secure M B K H)
    (c : secure N C R S) :
    secure (fork L (fork M N)) (fork (fork A B) C) True False := by
  intro p q x y h g k
  obtain ⟨z,w,i,j,u,v,m,n,d⟩ := turn_room h g k
  obtain ⟨s,s₁,s₂⟩ := a u.symm i.symm (.inr (.inl rfl))
  obtain ⟨t,t₁,t₂⟩ := b d d (.inl rfl)
  obtain ⟨l,l₁,l₂⟩ := c m n (.inl rfl)
  refine ⟨_,.split s₁ (.split t₁ l₁ j) g,?_⟩
  simpa only [List.append_assoc,List.cons_append] using Strip.split (.split s₂ t₂ v.symm) l₂ h

end Canopy

end Xinghan.Plane
