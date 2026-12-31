import RimProbeCutSide

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

def shadeTips (R : V → V → Prop) (S : Finset V) (x : V → Bool) (a b : V) :=
  (friends R (friends R S a) b).filter (fun c => x a ≠ x c)

lemma edgeEnds.smaller (T : Finset V) (p : ∀ i ∈ T, ∀ j ∈ T, R i j → L i j) :
    edgeEnds R T ≤ edgeEnds L T := by
  apply Finset.sum_le_sum
  intro i t
  apply Finset.card_le_card
  intro j u
  obtain ⟨m,w⟩ := friend_mem.mp u
  exact friend_mem.mpr ⟨m,p i t j m w⟩

lemma shadeTips.budget (z : Neighbours R)
    (h : x a = x b) (T : Finset V) (r : T ⊆ S) (u : a ∉ T) (v : b ∉ T) :
    let U := crossOnly R x
    let W := crossOnly (contractAt R a b) x
    (friends U T a).card + (friends U T b).card ≤
      (friends W T b).card + (shadeTips R S x a b).card := by
  let U := crossOnly R x
  let W := crossOnly (contractAt R a b) x
  have l : friends U T a ∪ friends U T b ⊆ friends W T b := by
    intro j d
    rcases Finset.mem_union.mp d with k|k
    · obtain ⟨y,w,t⟩ := friend_mem.mp k
      have n : j ≠ a := fun i => u (i ▸ y)
      exact friend_mem.mpr ⟨y,⟨fun i => v (i.symm ▸ y),a,j,w,fuse_here _ _,ite_eq_right n⟩,
        h ▸ t⟩
    obtain ⟨y,w,t⟩ := friend_mem.mp k
    exact friend_mem.mpr ⟨y,fixed_edge z (m:=fuse a b) (fuse_there a b)
      (ite_eq_right (show j ≠ a from fun i => u (i ▸ y))) w,t⟩
  have p : friends U T a ∩ friends U T b ⊆ shadeTips R S x a b := by
    intro j d
    obtain ⟨y,w⟩ := Finset.mem_inter.mp d
    obtain ⟨m,n,t⟩ := friend_mem.mp y
    exact Finset.mem_filter.mpr ⟨friend_mem.mpr ⟨friend_mem.mpr ⟨r m,n⟩,
      (friend_mem.mp w).2.1⟩,t⟩
  change (friends U T a).card + (friends U T b).card ≤ _
  rw [←Finset.card_union_add_card_inter]
  exact Nat.add_le_add (Finset.card_le_card l) (Finset.card_le_card p)
end Frontier

end Xinghan.Plane
