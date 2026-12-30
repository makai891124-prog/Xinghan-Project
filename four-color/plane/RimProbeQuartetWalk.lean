import RimProbeQuartetFace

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

def passesEdge (R : V → V → Prop) (x : V) (F H : ℕ → V → Hue) (i : ℕ) :=
  ∃ a b, a ≠ x ∧ b ≠ x ∧ (R a b ∨ R b a) ∧ H i a = F i b

lemma passesEdge.room (h : ¬passesEdge R x F H i) (u : omitAt R x a b) :
    H i a ≠ F i b ∧ H i b ≠ F i a :=
  ⟨fun d => h ⟨a,b,u.1,u.2.1,.inl u.2.2,d⟩,
   fun d => h ⟨b,a,u.2.1,u.1,.inr u.2.2,d⟩⟩

lemma walk_passes (q : ∀ i, i < 10 → ¬passesEdge R x F H i)
    (g : ReflTransGen (slotMove R x S F H) (0,a) u) :
    (u.2 = a ∧ ReflTransGen (stayPut R x S F H a) 0 u.1) ∨
      ReflTransGen (stayPut R x S F H a) 0 10 := by
  induction g with
  | refl => exact .inl ⟨rfl,.refl⟩
  | @tail u v _ m ih =>
    rcases ih with ⟨d,t⟩|t
    · by_cases e : u.1 = 10
      · exact .inr (e ▸ t)
      have i : u.1 < 10 := lt_of_le_of_ne m.1.1 e
      rcases m.2.2 with ⟨l,r,j⟩|⟨p,_⟩
      · rw [←l] at j
        exact (q u.1 i ⟨_,_,(Finset.mem_erase.mp m.1.2.1).1,
          (Finset.mem_erase.mp m.2.1.2.1).1,r,j⟩).elim
      have w := p.symm.trans d
      exact .inl ⟨w,t.tail (by
        unfold stayPut
        rw [show (u.1,a)=u from Prod.ext rfl d.symm,
          show (v.1,a)=v from Prod.ext rfl w.symm]
        exact m)⟩
    exact .inr t
end Frontier

end Xinghan.Plane
