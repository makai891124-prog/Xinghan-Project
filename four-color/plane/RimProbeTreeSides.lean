import RimProbeTreeConnected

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


lemma lostTwo.pair_bound (S : Finset V) (x : V) (f g : V → Hue) :
    (lostTwo (S.erase x) f g).card + (lostTwo (S.erase x) g f).card ≤
      (recolouredSet S x f g).card := by
  have p : Disjoint (lostTwo (S.erase x) f g) (lostTwo (S.erase x) g f) :=
    Finset.disjoint_left.mpr fun _ a b => (Finset.mem_filter.mp a).2.2 (Finset.mem_filter.mp b).2.1
  rw [←Finset.card_union_of_disjoint p]
  apply Finset.card_le_card
  intro a e
  rw [recolouredSet.mem]
  rcases Finset.mem_union.mp e with u|u
  · obtain ⟨l,r,t⟩ := Finset.mem_filter.mp u
    exact ⟨(Finset.mem_erase.mp l).1,(Finset.mem_erase.mp l).2,fun m => t (m.symm.trans r)⟩
  obtain ⟨l,r,t⟩ := Finset.mem_filter.mp u
  exact ⟨(Finset.mem_erase.mp l).1,(Finset.mem_erase.mp l).2,fun m => t (m.trans r)⟩

lemma nearSet.bound (S : Finset V) (x a : V) (B : ℕ → V → Hue) (n : ℕ) (i : Fin 5) :
    (nearSet S x a (fromTick B n) i).card + (farSet S x a (fromTick B n) i).card ≤
    (recolouredSet S x (B (n+(2*i.val+3))) (B (n+(2*i.val+3)+10))).card := by
  simp only [nearSet,farSet,fromTick,←Nat.add_assoc]
  split
  · exact lostTwo.pair_bound _ _ _ _
  rw [Nat.add_comm]
  exact lostTwo.pair_bound _ _ _ _
end Frontier

end Xinghan.Plane
