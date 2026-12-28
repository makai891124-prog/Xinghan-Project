import FourteenOriginPlaneResult

/-! 一张地图上的所有有向邻接共用一个乘积空间。反向读取同一条边时配对交换。 -/

namespace Xinghan.Joint.OriginAtlas

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point Place Chart origin shift rotate view frame quadrant
  report upper lower mate cw ccw across pair choose)
variable {p q o r b : Point} {d k : Int} {c : Chart} {j : Place}

open Xinghan.Boundary (Proper Colorable)
variable {f g : V → Color} {s l : List V}

abbrev Space (G : Graph V) := ∀ x y, G.edge x y → Chart

def aligned (A : Space G) := ∀ x y (h : G.edge x y),
  A y x (G.symm h) = MovingOrigin.reverse (A x y h)

def cluster (A : Space G) (x : V) (a : Color) :=
  ∀ y (h : G.edge x y), (pair (A x y h)).1 = a

def joined (A : Space G) := ∀ x y z (h : G.edge x y) (k : G.edge x z),
  (pair (A x y h)).1 = (pair (A x z k)).1

def coherent (A : Space G) := aligned A ∧ joined A

def encode (G : Graph V) (f : V → Color) : Space G :=
  fun x y _ => choose (f x) (f y)

variable {A : Space G}

theorem opposite (k : aligned A) (h : G.edge x y) :
    (pair (A y x (G.symm h))).1 = (pair (A x y h)).2 := by
  rw [k x y h,MovingOrigin.reversed]

theorem encode_pair (h : Proper G.edge f) (j : G.edge x y) :
    pair (encode G f x y j) = (f x,f y) :=
  MovingOrigin.forward (h x y j)

theorem encode_ok (h : Proper G.edge f) : coherent (encode G f) := by
  constructor
  · intro x y j
    apply MovingOrigin.one_to_one
    rw [MovingOrigin.reversed,encode_pair h,encode_pair h]
  intro x y z e k
  rw [encode_pair h,encode_pair h]

theorem different (k : aligned A) (h : G.edge x y)
    (a : cluster A x α) (b : cluster A y β) : α ≠ β := by
  rw [← a _ h,← b _ (G.symm h),opposite k h]
  exact MovingOrigin.different _ _

theorem partitions (k : aligned A) (h : G.edge x y) :
    ¬∃ a, cluster A x a ∧ cluster A y a := by
  rintro ⟨_,a,b⟩
  exact different k h a b rfl

theorem unique (h : G.edge x y) (a : cluster A x α) (b : cluster A x β) :
    α = β := (a _ h).symm.trans (b _ h)

theorem all_edges : joined A ↔ ∀ x, ∃ a, cluster A x a := by
  constructor
  · intro j x
    by_cases h : ∃ y, G.edge x y
    · obtain ⟨y,u⟩ := h
      exact ⟨_,fun z k => j x z y k u⟩
    exact ⟨(false,false),fun z e => False.elim (h ⟨z,e⟩)⟩
  intro t x y z e h
  obtain ⟨_,u⟩ := t x
  exact (u _ e).trans (u _ h).symm

end Xinghan.Joint.OriginAtlas
