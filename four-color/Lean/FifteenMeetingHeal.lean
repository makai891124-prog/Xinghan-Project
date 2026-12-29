import FifteenMeetingChange

/-!
在每块保留下来的居中分量里，只要所有新邻点同号，就翻到全部为零。最后把刚换分组的地点标成一，给出明确修复。
-/
namespace Xinghan.Marked.Meeting

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)
open MovingOrigin (Place Chart)

variable {S : Type} {G : Graph S} {p q f r : S → Bool} {fs : List (Face S)}
variable {v w : S → S → Bool} {i j k a b : S} {s : List S}
variable {u : S}

open Classical

noncomputable def orient (G : Graph S) (p : S → Bool) (u : S) (q : S → Bool) (i : S) :=
  decide (∃ j, Piece G p u i j ∧ New G p u j ∧ q j=true)

theorem same_orient (e : Core G p u i j) (q : S → Bool) :
    orient G p u q i = orient G p u q j := by
  have t : Piece G p u i = Piece G p u j := Compass.reach_id (core_reverse G p u) e
  simp only [orient,t]

theorem new_orient (t : Compatible G p u q) (e : New G p u i) :
    orient G p u q i = q i := by
  apply Bool.eq_iff_iff.mpr
  rw [orient,decide_eq_true_eq]
  exact ⟨fun ⟨j,h,l,z⟩ => (t i j e l h).trans z,fun h => ⟨i,⟨_,.stay i⟩,e,h⟩⟩

noncomputable def heal (G : Graph S) (p : S → Bool) (u : S) (q : S → Bool) (i : S) :=
  if i=u then true else q i ^^ orient G p u q i

theorem linked (t : Compatible G p u q) (e : New G p u i) :
    heal G p u q i=false := by
  have k := Moving.irreflexive G _ _ e.1
  simp [heal,Ne.symm k,new_orient t e]

theorem healed (z : Good G p u q) (m : Compatible G p u q) :
    Alternates G (sides (toggle p u)) (heal G p u q) := by
  intro a b e
  by_cases i : a=u
  · subst a
    rw [linked m ((retied e.1).mp e)]
    simp [heal]
  by_cases j : b=u
  · subst b
    have r : Symmetric G (sides (toggle p u)) :=
      fun _ _ _ => Bool.xor_comm _ _
    rw [linked m ((retied (G.symm e.1)).mp (mid_ways r _ _ e))]
    simp [heal]
  have h := outside e i j
  simp only [heal,ite_eq_right i,ite_eq_right j,← one,xor4,same_orient h q,Bool.xor_self,
    Bool.xor_false]
  exact (one _ _).mpr (z _ _ h)

end Xinghan.Marked.Meeting
