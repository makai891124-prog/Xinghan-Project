import RimProbeLoneStar

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable [Fintype V]
variable {s i j : Fin 5} {r l₁ l₂ : Hue}


theorem MaximalNet.darts_exact (z : MaximalNet R S) :
    edgeEnds R S + 12 = 6 * S.card := by
  obtain ⟨D,_,G,k,h,m⟩ := cheapest z.drawn
  have v := z.dart_count h m
  have e := face_neighbours z.toCriticalNet h m (fun _ _ => (1:ℤ))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,← Nat.cast_sum] at e
  unfold edgeEnds
  omega

theorem FullFan.edge_budget (h : FullFan R x p) (z : MaximalNet R S) :
    edgeEnds R (S.erase x) + 16 = 6 * (S.erase x).card := by
  have u := z.darts_exact
  have v : x ∈ S := (z.names _ _ (h.spoke 0)).1
  have e : friends R (S.erase x) x = friends R S x := by
    ext a
    simp only [friend_mem,Finset.mem_erase]
    exact ⟨fun m => ⟨m.1.2,m.2⟩,fun m => ⟨⟨(z.simple.diff _ _ m.2).symm,m.1⟩,m.2⟩⟩
  have b := edgeEnds_insert (S:=S.erase x) z.simple (Finset.notMem_erase x S)
  rw [Finset.insert_erase v,e,h.card z.toCriticalNet] at b
  have l := Finset.card_erase_add_one v
  omega

end Frontier

end Xinghan.Plane
