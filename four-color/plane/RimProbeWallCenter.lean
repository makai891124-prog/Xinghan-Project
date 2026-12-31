import RimProbeWallOther

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

variable {e : S × S} {r w : S → Bool} {u v : S}

variable {P Q : V → Prop}


lemma cutWall.named (z : Neighbours R) (u : S) (k : e ∈ cutWall (arcPorts R S) (spotKey u)) :
    (otherTip u e).val ∈ friends R S u.val := by
  refine friend_mem.mpr ⟨(otherTip u e).property,?_⟩
  have t := (arcPorts.mem.mp (cutWall.mem.mp k).1).1
  rcases cutWall.hub k with s|s
  · rw [s] at t; exact t
  rw [s] at t
  exact z.back _ _ t

lemma cutWall.spoke (z : Neighbours R) (u v : S) (h : R u.val v.val) :
    ∃ e ∈ cutWall (arcPorts R S) (spotKey u), otherTip u e = v := by
  have n : v ≠ u := fun p => z.diff _ _ h (congrArg _ p.symm)
  rcases (arcPorts.exact z S u v).mpr h with a|a
  · exact ⟨(u,v),cutWall.mem.mpr ⟨a,by simp [spotKey,n]⟩,by simp [otherTip]⟩
  exact ⟨(v,u),cutWall.mem.mpr ⟨a,by simp [spotKey,n]⟩,by simp [otherTip,n]⟩

theorem cutWall.star (z : Neighbours R) (u : S) :
    (cutWall (arcPorts R S) (spotKey u)).card = (friends R S u.val).card := by
  refine Finset.card_bij (fun e _ => (otherTip u e).val)
    (fun _ h => cutWall.named z u h) ?_ ?_
  · exact fun _ h _ k q => cutWall.other (arcPorts.single R S) h k (Subtype.ext q)
  intro i h
  obtain ⟨w,v⟩ := friend_mem.mp h
  obtain ⟨e,k,m⟩ := cutWall.spoke z u ⟨i,w⟩ v
  exact ⟨e,k,congrArg Subtype.val m⟩

end Frontier

end Xinghan.Plane
