import FourteenGridWindowRim

/-! 先固定任意的观测顺序和每处的角度。每个候选位置配两架坐标，任意交换时间仍能读回全图。 -/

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

variable {L : List Point} {ds : Point → Point} {A : List Camera}

def tape (α : Color) (ds : Point → Point) (L : List Point) : List Camera :=
  L.flatMap fun p => [place α (ds p) p, place α (opposite (ds p)) p]

def same_data (α : Color) (S T : Point → Prop) (A : List Camera) :=
  ∀ f, f ∈ A → ∀ g, g ∈ A → (hits (reads α) S (f,g) ↔ hits (reads α) T (f,g))

def on_list (S : Point → Prop) (L : List Point) := ∀ p, S p → p ∈ L

theorem length (α : Color) (ds : Point → Point) (L : List Point) :
    (tape α ds L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [tape,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
    omega

theorem included (h : p ∈ L) (α : Color) (ds : Point → Point) :
    place α (ds p) p ∈ tape α ds L ∧ place α (opposite (ds p)) p ∈ tape α ds L :=
  ⟨List.mem_flatMap.mpr ⟨p,h,by simp⟩,List.mem_flatMap.mpr ⟨p,h,by simp⟩⟩

theorem all_clear (h : A.Perm (tape α ds L)) : ∀ c, c ∈ A → clear c := by
  intro c k
  obtain ⟨p,_,u⟩ := List.mem_flatMap.mp (h.mem_iff.mp k)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl <;> exact safe _ _ _

theorem known (h : A.Perm (tape α ds L)) (e : same_data α S T A)
    (u : p ∈ L) (w : ds p ≠ (0,0)) : S p ↔ T p := by
  obtain ⟨j,k⟩ := included u α ds
  exact (point w p α).symm.trans ((e _ (h.mem_iff.mpr j) _ (h.mem_iff.mpr k)).trans
    (point w p α))

theorem reconstruct (h : A.Perm (tape α ds L))
    (d : ∀ p, p ∈ L → ds p ≠ (0,0)) (u : on_list S L) (v : on_list T L) :
    same_data α S T A ↔ S = T := by
  constructor
  · intro e
    funext p
    apply propext
    by_cases k : p ∈ L
    · exact known h e k (d _ k)
    exact ⟨fun a => False.elim (k (u p a)),fun a => False.elim (k (v p a))⟩
  rintro rfl
  exact fun _ _ _ _ => Iff.rfl

end Xinghan.Joint.GridWindow
