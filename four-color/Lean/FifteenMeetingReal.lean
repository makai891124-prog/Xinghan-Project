import FifteenMeetingCompare

/-!
固定一份已经相容的几何观测，比较每条边的原点位置，无需观测其起始角。可同时改变的位置集恰好是若干类偏移边的并。
-/
namespace Xinghan.Marked.Meeting

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)
open MovingOrigin (Place Chart)

variable {S : Type} {G : Graph S} {p q f r : S → Bool} {fs : List (Face S)}
variable {v w : S → S → Bool} {i j k a b : S} {s : List S}

def changedAt (A B : OriginAtlas.Space G) (i j : S) (e : G.edge i j) :=
  decide ((A i j e).pos ≠ (B i j e).pos)

theorem measured (l : Fits G v p q) (h : Fits G v f r) (e : G.edge i j) :
    changedAt (field G p q) (field G f r) i j e = changes v p q f r i j := by
  unfold changedAt field changes
  cases z : v i j with
  | false =>
    rw [diagonal ((alike l.1 e).mp z) (l.2 _ _ ⟨e,z⟩),diagonal ((alike h.1 e).mp z) (h.2 _ _ ⟨e,z⟩)]
    rfl
  | true =>
    rw [side_read ((unlike l.1 e).mp z),side_read ((unlike h.1 e).mp z)]
    cases direction p q i j <;> cases direction f r i j <;> rfl

theorem realizes (r : Eliminate.validFaces G fs) (g : Gauge.exact_table G fs)
    (t : Fits G v p q) (m : Allowed G v w) :
    ∃ f, Fits G v p f ∧ ∀ i j (e : G.edge i j),
      changedAt (field G p q) (field G p f) i j e = w i j := by
  obtain ⟨f,k,z⟩ := (free r g (symmetric_of_split t.1) (required t r)).mp m
  have h := shifted t k
  refine ⟨_,h,?_⟩
  intro i j e
  rw [measured t h,changes,switch_eq,z _ _ e]
  cases a : v i j
  · rw [m.1 _ _ ⟨e,a⟩]; rfl
  rfl

theorem exact_shifts (sG : Supports G s) (r : Eliminate.validFaces G fs)
    (g : Gauge.exact_table G fs) {A : OriginAtlas.Space G} (h : Actual G v A) :
    Allowed G v w ↔ ∃ B, Actual G v B ∧ ∀ i j (e : G.edge i j), changedAt A B i j e=w i j := by
  obtain ⟨p,q,t,rfl⟩ := recover sG h
  constructor
  · intro m
    obtain ⟨f,z,l⟩ := realizes r g t m
    exact ⟨_,fields z,l⟩
  rintro ⟨B,k,u⟩
  obtain ⟨f,l,b,rfl⟩ := recover sG k
  have d := all_changes t b
  have z (i j : S) (e : G.edge i j) : w i j = changes v p q f l i j :=
    (u _ _ e).symm.trans (measured t b e)
  refine ⟨fun i j e => (z _ _ e.1).trans (d.1 _ _ e),?_⟩
  intro i j a b x y e
  rw [z _ _ x.1,z _ _ y.1,d.2 i j a b x y e]

end Xinghan.Marked.Meeting
