import RimProbeGridAxis

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}
variable {I J H : Finset Hue} {r s : Hue}
variable {F : Finset S} {j₀ : S × S}

def edgeFree (R : V → V → Prop) (F : Finset S) : Prop :=
  ∀ i ∈ F, ∀ j ∈ F, ¬ R i j

lemma edgeFree.out (p : edgeFree R F) (m : Neighbours R)
    (a : i ∈ F) (e : j₀ ∈ cutWall (arcPorts R S) (spotKey i)) :
    otherTip i j₀ ∉ F := by
  have u := friend_mem.mp (cutWall.named m i e)
  exact fun h => p _ a _ h u.2

lemma edgeFree.separate (p : edgeFree R F) (m : Neighbours R) :
    Set.PairwiseDisjoint (↑F : Set S) (fun i => cutWall (arcPorts R S) (spotKey i)) := by
  intro i a j b n
  apply Finset.disjoint_left.mpr
  intro e c d
  have h := p.out m a c
  rcases cutWall.hub c with u|u <;> rcases cutWall.hub d with v|v
  · exact n ((congrArg Prod.fst u).symm.trans (congrArg Prod.fst v))
  · have k : otherTip i e = j := (congrArg Prod.snd u).symm.trans (congrArg Prod.snd v)
    exact h (k.symm ▸ b)
  · have k : otherTip i e = j := (congrArg Prod.fst u).symm.trans (congrArg Prod.fst v)
    exact h (k.symm ▸ b)
  exact n ((congrArg Prod.snd u).symm.trans (congrArg Prod.snd v))

lemma edgeFree.cut (p : edgeFree R F) (m : Neighbours R) :
    F.biUnion (fun i => cutWall (arcPorts R S) (spotKey i)) ⊆
      cutWall (arcPorts R S) (fun i => decide (i ∈ F)) := by
  intro e t
  obtain ⟨i,a,b⟩ := Finset.mem_biUnion.mp t
  have q := p.out m a b
  refine cutWall.mem.mpr ⟨(cutWall.mem.mp b).1,?_⟩
  rcases cutWall.hub b with u|u <;> rw [u] <;> simp [a,q]

end Frontier

end Xinghan.Plane
