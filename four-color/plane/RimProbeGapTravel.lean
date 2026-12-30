import RimProbeGapFinal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

open Relation
variable {F H : ℕ → V → Hue} {i j : ℕ} {u : ℕ × V}

lemma walk_gap (q : ∀ i, 0 < i → i < 10 → ¬passesEdge R x F H i)
    (w : a ∈ S.erase x)
    (g : ReflTransGen (slotMove R x S F H) (0,a) u) :
    ∃ z ∈ S.erase x, (u.2 = z ∧ ReflTransGen (stayPut R x S F H z) 0 u.1) ∨
      ReflTransGen (stayPut R x S F H z) 0 10 := by
  induction g with
  | refl => exact ⟨a,w,.inl ⟨rfl,.refl⟩⟩
  | @tail u v _ m ih =>
    obtain ⟨z,e,⟨d,t⟩|t⟩ := ih
    · by_cases h : u.1 = 10
      · exact ⟨z,e,.inr (h ▸ t)⟩
      have i : u.1 < 10 := lt_of_le_of_ne m.1.1 h
      rcases m.2.2 with ⟨l,r,j⟩|⟨p,_⟩
      · by_cases a₀ : u.1 = 0
        · have b₀ : v.1 = 0 := l.symm.trans a₀
          refine ⟨v.2,m.2.1.2.1,.inl ⟨rfl,?_⟩⟩
          rw [b₀]
        rw [←l] at j
        exact (q u.1 (by omega) i ⟨_,_,(Finset.mem_erase.mp m.1.2.1).1,
          (Finset.mem_erase.mp m.2.1.2.1).1,r,j⟩).elim
      have u' := p.symm.trans d
      exact ⟨z,e,.inl ⟨u',t.tail (by
        unfold stayPut
        rw [show (u.1,z)=u from Prod.ext rfl d.symm,
          show (v.1,z)=v from Prod.ext rfl u'.symm]
        exact m)⟩⟩
    exact ⟨z,e,.inr t⟩
end Frontier

end Xinghan.Plane
