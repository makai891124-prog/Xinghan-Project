import RimProbeGapInside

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

variable [Fintype V]

theorem FullFan.inside
 (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    ∃ i, 0 < i ∧ i < 10 ∧ passesEdge R x B (fromTick B 10) (n+i) := by
  have l := h.film z b n
  have r := h.film z b (n+10)
  rw [loop_ten] at r
  obtain ⟨i,s,j,a,c,d,e,w,u⟩ := ((h.rotate_five _).open_films z).inside
    (z.triangles x) l r (fun _ _ => rfl)
  refine ⟨i,s,j,a,c,d,e,w,?_⟩
  unfold fromTick at u ⊢
  rwa [show 10+(n+i)=n+10+i by omega]

omit [Fintype V] in
lemma passesEdge.earlier (t : passesEdge R x B (fromTick B 10) (n+10))
    (e : ∀ a, a ≠ x → B (n+20) a = B n a) :
    passesEdge R x B (fromTick B 10) n := by
  obtain ⟨a,c,d,f,v,s⟩ := t
  refine ⟨c,a,f,d,v.symm,?_⟩
  unfold fromTick at s ⊢
  rw [show 10+(n+10)=n+20 by omega,e a d] at s
  rw [Nat.add_comm 10 n]
  exact s.symm

theorem FullFan.two_passes
 (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ)
    (g : ∀ t a, a ≠ x → B (t+20) a = B t a) :
    ∃ i j : Fin 10, i ≠ j ∧ passesEdge R x B (fromTick B 10) (n+i.val) ∧
      passesEdge R x B (fromTick B 10) (n+j.val) := by
  obtain ⟨i,u,v,w⟩ := h.inside z b n
  obtain ⟨j,k,l,m⟩ := h.inside z b (n+i)
  by_cases t : i+j < 10
  · refine ⟨⟨i,v⟩,⟨i+j,t⟩,?_,w,?_⟩
    · exact fun r => (show i ≠ i+j by omega) (congrArg Fin.val r)
    rwa [Nat.add_assoc] at m
  refine ⟨⟨i,v⟩,⟨i+j-10,by omega⟩,?_,w,?_⟩
  · exact fun r => (show i ≠ i+j-10 by omega) (congrArg Fin.val r)
  apply passesEdge.earlier _ (g _)
  change passesEdge R x B (fromTick B 10) (n+(i+j-10)+10)
  rwa [show n+(i+j-10)+10=n+i+j by omega]
end Frontier

end Xinghan.Plane
