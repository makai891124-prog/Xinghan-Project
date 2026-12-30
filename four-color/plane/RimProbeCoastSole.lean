import RimProbeCoastFan

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

def recolouredSet (S : Finset V) (x : V) (f g : V → Hue) :=
  (S.erase x).filter (fun v => f v ≠ g v)

lemma recolouredSet.mem : a ∈ recolouredSet S x f g ↔ a ≠ x ∧ a ∈ S ∧ f a ≠ g a := by
  simp only [recolouredSet,Finset.mem_filter,Finset.mem_erase,and_assoc]

lemma recolouredSet.outer (t : a ∈ recolouredSet S x f g) (e : R a b)
    (u : b ∈ S) (d : b ≠ x) (j : b ∉ recolouredSet S x f g)
    (z : Neighbours R) :
    b ∈ landing R S (recolouredSet S x f g) ∧ f b = g b ∧
      Cuts.diff (f a) (f b) ≠ Cuts.diff (g a) (g b) := by
  have b₁ : f b = g b := by_contra fun q => j (recolouredSet.mem.mpr ⟨d,u,q⟩)
  refine ⟨landing.mem.mpr ⟨u,j,a,t,z.back _ _ e⟩,b₁,?_⟩
  rw [b₁]
  exact (by decide : ∀ l m n : Hue, l ≠ m → Cuts.diff l n ≠ Cuts.diff m n)
    _ _ _ (recolouredSet.mem.mp t).2.2

lemma recolouredSet.sole (z : MaximalNet R S)
    (m : a ∈ recolouredSet S x f g) (l : (recolouredSet S x f g).card ≤ 1)
    (e : ¬R x a) (r : Proper (omitAt R x) f) (s : Proper (omitAt R x) g) :
    6 ≤ (friends R S a).card := by
  obtain ⟨w,k,o⟩ := recolouredSet.mem.mp m
  have u (b) (t : R a b) : b ≠ x := by
    rintro rfl
    exact e (z.simple.back _ _ t)
  have v (b) (t : R a b) : f b = g b := by
    have d : b ∉ recolouredSet S x f g :=
      fun n => z.simple.diff _ _ t (Finset.card_le_one.mp l a m b n)
    exact (recolouredSet.outer m t (z.names _ _ t).2 (u _ t) d z.simple).2.1
  have h := at_least_five z.toCriticalNet k
  by_contra! q
  obtain ⟨p,n⟩ := z.fan k (show (friends R S a).card = 5 by omega)
  have t : goodWord (f ∘ p) := by
    intro i
    exact r ⟨u _ (n.spoke _),u _ (n.spoke _),n.next_five i⟩
  apply o
  apply missesAt.unique t (fun i => (r ⟨w,u _ (n.spoke _),n.spoke i⟩).symm)
  intro i
  rw [comp_apply,v _ (n.spoke i)]
  exact (s ⟨w,u _ (n.spoke _),n.spoke i⟩).symm
end Frontier

end Xinghan.Plane
