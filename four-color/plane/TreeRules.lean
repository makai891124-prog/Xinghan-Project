import TreeTurn

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

variable {L M N A B C : Shape} {I J K H : Prop}

/-- Finite derivations with two boundary bits. No completeness
    hypothesis on these rules is part of their soundness. -/
inductive Assembled : Shape → Shape → Prop → Prop → Prop where
  | base : Assembled leaf leaf False False
  | reverse {T U : Shape} {I J : Prop} : Assembled T U I J → Assembled U T J I
  | fans {T : Shape} (i j : ℕ) : deg T = i+1+j →
      Assembled T (twoFans i j) (flags T i).1 (flags T i).2
  | parallel {l r A B : Shape} {I J K H : Prop} : Assembled l A I J → Assembled r B K H →
      Assembled (fork l r) (fork A B) False False
  | turn {L M N A B C : Shape} {I J K H R S : Prop} :
      Assembled L A I J → Assembled M B K H → Assembled N C R S →
      Assembled (fork L (fork M N)) (fork (fork A B) C) True False
  | left {T U l A : Shape} {I J K H : Prop} : Assembled T U I J → 0 < deg T → Assembled l A K H →
      Assembled (fork l T) (beginWith A U) (¬ I) J
  | right {T U r A : Shape} {I J K H : Prop} : Assembled T U I J → 0 < deg T → Assembled r A K H →
      Assembled (fork T r) (endWith A U) I (¬ J)

theorem rules_sound (k : Assembled T U I J) : secure T U I J := by
  induction k with
  | base => exact secure_leaf _ _
  | reverse _ ih => exact secure_symm ih
  | fans i j d => exact secure_fans _ i j d
  | parallel _ _ il ir => exact secure_fork il ir
  | turn _ _ _ il im ir => exact secure_turn il im ir
  | left _ n _ i j => exact grow_left i n j
  | right _ n _ i j => exact grow_right i n j

theorem rules_nonzero (k : Assembled T U I J) :
    ∃ x : Field T, alive x ∧ alive (transport (secure_equal (rules_sound k)) x) :=
  (shared_iff (secure_equal (rules_sound k))).mp (secure_shared (rules_sound k))

def TreeGoal : Prop := ∀ (T U : Shape), deg T = deg U → shared T U
def TernaryGoal : Prop :=
  ∀ (T U : Shape) (h : deg T = deg U), ∃ x : Field T, alive x ∧ alive (transport h x)
def TwoBitsGoal : Prop :=
  ∀ (T U : Shape), deg T = deg U → ∃ I J, secure T U I J

theorem tree_iff_ternary : TreeGoal ↔ TernaryGoal :=
  ⟨fun k T U h => (shared_iff h).mp (k T U h),fun k T U h => (shared_iff h).mpr (k T U h)⟩

theorem bits_suffice (k : TwoBitsGoal) : TreeGoal := by
  intro T U h
  obtain ⟨_,_,s⟩ := k T U h
  exact secure_shared s

end Canopy

end Xinghan.Plane
