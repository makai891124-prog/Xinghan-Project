import FifteenMeetingBands

/-!
任意指定若干类同时翻号，逐边差都能在同一张图中实现。这里用面表精确性证明充分性，无需先有合法着色。
-/
namespace Xinghan.Marked.Meeting

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)
open MovingOrigin (Place Chart)

variable {S : Type} {G : Graph S} {p q f r : S → Bool} {fs : List (Face S)}
variable {v w : S → S → Bool} {i j k a b : S} {s : List S}

def Allowed (G : Graph S) (v w : S → S → Bool) :=
  (∀ i j, Middle G v i j → w i j=false) ∧
  ∀ i j a b, Side G v i j → Side G v a b → Band G v i j a b → w i j=w a b

theorem zero_between (h : Allowed G v w) (e : Middle G v i j) (u : Symmetric G v)
    (t : Side G v j k) (z : Side G v k i) :
    w i j=false ∧ w j k=w k i :=
  ⟨h.1 i j e,h.2 _ _ _ _ t z (.inr ⟨(blocks u e).symm,rfl⟩)⟩

theorem reversible (u : Symmetric G v) (h : Allowed G v w) :
    Symmetric G w := by
  intro i j e
  cases t : v i j with
  | false => rw [h.1 _ _ ⟨e,t⟩,h.1 _ _ (mid_ways u _ _ ⟨e,t⟩)]
  | true =>
    exact h.2 _ _ _ _ ⟨e,t⟩ ⟨G.symm e,(u _ _ e).symm.trans t⟩ (.inr ⟨rfl,rfl⟩)

theorem local_even (r : Eliminate.validFaces G fs) (u : Symmetric G v)
    (m : Centered fs v) (h : Allowed G v w) : EvenFaces fs w := by
  intro a b c t
  obtain ⟨i,j,k⟩ := Gauge.tri_edges r t
  rcases m _ _ _ t with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
  · obtain ⟨f,l⟩ := zero_between h ⟨i,x⟩ u ⟨j,y⟩ ⟨k,z⟩
    simp [f,l]
  · obtain ⟨f,l⟩ := zero_between h ⟨j,y⟩ u ⟨k,z⟩ ⟨i,x⟩
    simp [f,l]
  obtain ⟨f,l⟩ := zero_between h ⟨k,z⟩ u ⟨i,x⟩ ⟨j,y⟩
  simp [f,l]

theorem free (r : Eliminate.validFaces G fs) (g : Gauge.exact_table G fs)
    (u : Symmetric G v) (m : Centered fs v) :
    Allowed G v w ↔ ∃ f, Constant G v f ∧ Compass.Solves G.edge w f := by
  constructor
  · intro h
    obtain ⟨f,t⟩ := integrate g (reversible u h) (local_even r u m h)
    exact ⟨_,fun i j e => (zero _ _).mp ((t _ _ e.1).trans (h.1 _ _ e)),t⟩
  rintro ⟨f,k,t⟩
  refine ⟨fun i j e => (t _ _ e.1).symm.trans ((zero _ _).mpr (k _ _ e)),?_⟩
  intro i j a b e z l
  rw [← t _ _ e.1,← t _ _ z.1]
  exact together k l

end Xinghan.Marked.Meeting
