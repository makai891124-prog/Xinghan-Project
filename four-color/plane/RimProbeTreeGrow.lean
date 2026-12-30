import RimProbeWheelFive

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}
variable {N m j : ℕ} {i : Fin 5}

variable {E : V → V → Prop} {F : V → Prop} {A D : Finset V}
variable {P : V × V → Prop}

def netArcs (E : V → V → Prop) (A : Finset V) :=
  (A ×ˢ A).filter (fun e => E e.1 e.2)

lemma netArcs.mem : (a,b) ∈ netArcs E A ↔ a ∈ A ∧ b ∈ A ∧ E a b := by
  simp [netArcs,and_assoc]

lemma netArcs.mono (t : A ⊆ D) : netArcs E A ⊆ netArcs E D := by
  rintro ⟨a,b⟩ u
  obtain ⟨m,n,k⟩ := netArcs.mem.mp u
  exact netArcs.mem.mpr ⟨t m,t n,k⟩

lemma netArcs.grow (r : ∀ a b, E a b → E b a) (m : a ∈ A) (t : b ∉ A) (e : E a b) :
    (netArcs E A).card + 2 ≤ (netArcs E (insert b A)).card := by
  have v : (a,b) ∉ netArcs E A := fun w => t (netArcs.mem.mp w).2.1
  have z : (b,a) ∉ insert (a,b) (netArcs E A) := by
    intro h
    rcases Finset.mem_insert.mp h with k|k
    · exact t ((show a=b from (congrArg Prod.fst k).symm) ▸ m)
    exact t (netArcs.mem.mp k).1
  have u := Finset.mem_insert_self b A
  have l : a ∈ insert b A := Finset.mem_insert_of_mem m
  have h : insert (b,a) (insert (a,b) (netArcs E A)) ⊆ netArcs E (insert b A) :=
    Finset.insert_subset (netArcs.mem.mpr ⟨u,l,r _ _ e⟩)
      (Finset.insert_subset (netArcs.mem.mpr ⟨l,u,e⟩)
        (netArcs.mono (Finset.subset_insert _ _)))
  have d := Finset.card_le_card h
  rwa [Finset.card_insert_of_notMem z,Finset.card_insert_of_notMem v] at d
end Frontier

end Xinghan.Plane
