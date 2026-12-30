import RimProbePowerCut

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I : Type} {a b c d : Hue} {f : (I → Hue) → Hue} {x y : I → Hue}

def choosesInk (f : (I → Hue) → Hue) (S : Finset I) :=
  ∀ a b, f (cutInk S a b) = barInk f a

variable {S T : Finset I}

lemma choosesInk.meet (h : choosesInk f S) (g : choosesInk f T)
    (k : combines f) : ∃ i ∈ S, i ∈ T := by
  by_contra! r
  apply k (x:=cutInk S q0 q1) (y:=cutInk T q0 q2) _ ((h _ _).trans (g _ _).symm)
  intro i
  unfold cutInk
  by_cases e : i ∈ S
  · rw [ite_eq_left e,ite_eq_right (r i e)]
    decide
  rw [ite_eq_right e]
  split <;> decide

variable [Fintype I]

def inkPositions (x : I → Hue) (a : Hue) := Finset.univ.filter (fun i => x i = a)

lemma inkPositions.iff {i : I} : i ∈ inkPositions x a ↔ x i = a := by
  simp [inkPositions]

theorem combines.positions (k : combines f) (t : f x = barInk f a) :
    choosesInk f (inkPositions x a) := by
  let S := inkPositions x a
  have v (c : Hue) (u : c ≠ a) : f (cutInk S c a) = barInk f c := by
    refine (k.cut S c a).resolve_right ?_
    intro e
    apply k (x:=x) (y:=cutInk S c a) _ (t.trans e.symm)
    intro i
    unfold cutInk
    split
    · rename_i y
      rw [inkPositions.iff.mp y]
      exact u.symm
    rename_i y
    exact fun q => y (inkPositions.iff.mpr q)
  intro c b
  change f (cutInk S c b) = _
  by_cases h : c = b
  · subst c
    exact (k.cut S b b).elim id id
  by_cases r : b = a
  · subst b
    exact v c h
  exact k.cross r (v b r) h

theorem choosesInk.follows (k : combines f) (p : choosesInk f S) :
    followsAt f S := by
  intro z b e
  obtain ⟨i,y,w⟩ := p.meet (k.positions e) k
  exact ⟨i,y,inkPositions.iff.mp w⟩
end Frontier

end Xinghan.Plane
