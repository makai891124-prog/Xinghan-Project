import FourteenGridWindowPair

/-! 四个邻点就足以遮住中心的逐时刻「存在」读数。共同命中能读出差别。 -/

namespace Xinghan.Joint.GridWindow

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point)
open OriginPlane (pull along norm scale)
open JointHit (single hits leaves pins separates)
open RotatingField (half sheet)
variable {b p q : Point} {S T : Point → Prop} {m n : Int}

def rim (p : Point) := p = (1,0) ∨ p = (-1,0) ∨ p = (0,1) ∨ p = (0,-1)
def cross (p : Point) := rim p ∨ p = (0,0)

theorem hidden (α : Color) (c : Camera) (h : reads α c (0,0)) : single (reads α) rim c := by
  obtain ⟨a,b⟩ := α
  obtain ⟨⟨x,y⟩,u,v⟩ := c
  have alternatives :
      reads (a,b) ((x,y),u,v) (1,0) ∨ reads (a,b) ((x,y),u,v) (-1,0) ∨
      reads (a,b) ((x,y),u,v) (0,1) ∨ reads (a,b) ((x,y),u,v) (0,-1) := by
    cases a <;> cases b <;>
      simp [reads,sheet,axes,scale,pull,half] at h ⊢ <;> omega
  rcases alternatives with t|t|t|t
  · exact ⟨_,.inl rfl,t⟩
  · exact ⟨_,.inr (.inl rfl),t⟩
  · exact ⟨_,.inr (.inr (.inl rfl)),t⟩
  exact ⟨_,.inr (.inr (.inr rfl)),t⟩

theorem same (α : Color) :
    single (reads α) rim = single (reads α) cross := by
  funext c
  apply propext
  constructor
  · rintro ⟨p,h,w⟩
    exact ⟨p,.inl h,w⟩
  rintro ⟨p,h,w⟩
  rcases h with k|rfl
  · exact ⟨p,k,w⟩
  exact hidden _ _ w

theorem distinct (α : Color) :
    hits (reads α) rim ≠ hits (reads α) cross := by
  intro h
  have m := (JointHit.all_sets (reads α)).mpr
    (fun p => ⟨_,_,narrow (b := (1,0)) (by decide) p α⟩) rim cross h
  have a : rim (0,0) := by rw [m]; exact .inr rfl
  exact (show ¬rim (0,0) by simp [rim]) a

theorem universal_hidden (α : Color) :
    DoubleControl.permit (reads α) rim = DoubleControl.permit (reads α) cross := by
  funext c
  apply propext
  constructor
  · intro h p k
    rcases k with u|rfl
    · exact h p u
    exact RotatingField.forced (J := axes) (p := (1,0)) (q := (-1,0))
      (by intro j; simp [axes,pull,scale]; omega) (show rim (1,0) from .inl rfl)
      (show rim (-1,0) from .inr (.inl rfl)) α c h
  exact fun e p u => e _ (.inl u)

end Xinghan.Joint.GridWindow
