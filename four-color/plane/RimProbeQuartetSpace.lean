import RimProbeQuartetCross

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

lemma MaximalNet.triangles (z : MaximalNet R S) (x : V) : touchesTriangle R x S := by
  intro a e
  obtain ⟨d,m⟩ := Finset.mem_erase.mp e
  obtain ⟨b,c,k,l,u,v,w⟩ := z.triangle_away m x
  exact ⟨b,c,⟨d,k,u⟩,⟨d,l,v⟩,⟨k,l,w⟩⟩

variable [Fintype V]

theorem FullFan.passes
 (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    ∃ i < 10, passesEdge R x B (fromTick B 10) (n+i) := by
  have l := h.film z b n
  have r := h.film z b (n+10)
  rw [loop_ten] at r
  obtain ⟨i,j,a,c,d,e,w,u⟩ := ((h.rotate_five _).open_films z).passes
    (z.triangles x) l r (fun _ _ => rfl)
  refine ⟨i,j,a,c,d,e,w,?_⟩
  unfold fromTick at u ⊢
  rwa [show 10+(n+i)=n+10+i by omega]
end Frontier

end Xinghan.Plane
