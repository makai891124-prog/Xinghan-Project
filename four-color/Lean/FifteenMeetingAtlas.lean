import FifteenMeetingPlace

/-!
给定哪些会面居中、哪些偏移，分成两套二值检验。允许不同时间和不同边的独立坐标架，但同一区域的符号与同一条边的反向读数必须对齐。
-/
namespace Xinghan.Marked.Meeting

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)
open MovingOrigin (Place Chart)

variable {S : Type} {G : Graph S} {p q f r : S → Bool} {fs : List (Face S)}
variable {v w : S → S → Bool} {i j k a b : S} {s : List S}

def Middle (G : Graph S) (v : S → S → Bool) (i j : S) := G.edge i j ∧ v i j=false
def Side (G : Graph S) (v : S → S → Bool) (i j : S) := G.edge i j ∧ v i j=true
def Split (G : Graph S) (v : S → S → Bool) (p : S → Bool) := Compass.Solves G.edge v p
def Alternates (G : Graph S) (v : S → S → Bool) (q : S → Bool) :=
  ∀ i j, Middle G v i j → q i≠q j
def Fits (G : Graph S) (v : S → S → Bool) (p q : S → Bool) :=
  Split G v p ∧ Alternates G v q

def Actual (G : Graph S) (v : S → S → Bool) (A : OriginAtlas.Space G) :=
  OriginAtlas.coherent A ∧ ∀ i j (e : G.edge i j), isSide (A i j e).pos = v i j

def field (G : Graph S) (p q : S → Bool) : OriginAtlas.Space G := fun i j _ => chooseAt p q i j

theorem zero (x y : Bool) : (x ^^ y) = false ↔ x=y := by cases x <;> cases y <;> decide
theorem one (x y : Bool) : (x ^^ y) = true ↔ x≠y := by cases x <;> cases y <;> decide

theorem alike (h : Split G v p) (e : G.edge i j) : v i j=false ↔ p i=p j := by
  rw [← h i j e,zero]

theorem unlike (h : Split G v p) (e : G.edge i j) : v i j=true ↔ p i≠p j := by
  rw [← h i j e,one]

theorem legal (h : Fits G v p q) :
    Boundary.Proper G.edge (fun i => sign (p i) (q i)) :=
  fun i j e => (sign_ne _ _ _ _).mpr (fun k => h.2 i j ⟨e,(alike h.1 e).mpr k⟩)

theorem fields (h : Fits G v p q) : Actual G v (field G p q) := by
  refine ⟨OriginAtlas.encode_ok (legal h),?_⟩
  intro a b e
  exact (at_edge (legal h _ _ e)).trans (by simp only [class_read,h.1 a b e])

theorem recover (sG : Supports G s) {A : OriginAtlas.Space G} (h : Actual G v A) :
    ∃ p q, Fits G v p q ∧ field G p q=A := by
  let c := OriginAtlas.decode A s
  have u : Boundary.Proper G.edge c := OriginAtlas.valid sG h.1
  have k : OriginAtlas.encode G c = A := OriginAtlas.encode_decode sG h.1
  have t : Split G v (fun i => classBit (c i)) := by
    intro a b e
    rw [← h.2 a b e,← k]
    exact (at_edge (u _ _ e)).symm
  refine ⟨_,fun i => (c i).1,⟨t,?_⟩,?_⟩
  · rintro i j ⟨e,l⟩ z
    change (c i).1 = (c j).1 at z
    apply u i j e
    have m : classBit (c i) = classBit (c j) := (alike t e).mp l
    calc
      c i = sign (classBit (c i)) (c i).1 := (back _).symm
      _ = sign (classBit (c j)) (c j).1 := by rw [m,z]
      _ = c j := back _
  apply Eq.trans _ k
  funext i j e
  simp only [field,chooseAt,back,OriginAtlas.encode]

theorem exact (sG : Supports G s) :
    (∃ A, Actual G v A) ↔ (∃ p, Split G v p) ∧ (∃ q, Alternates G v q) := by
  constructor
  · rintro ⟨A,h⟩
    obtain ⟨p,q,⟨l,r⟩,_⟩ := recover sG h
    exact ⟨⟨_,l⟩,⟨_,r⟩⟩
  rintro ⟨⟨p,l⟩,⟨q,r⟩⟩
  exact ⟨_,fields ⟨l,r⟩⟩

end Xinghan.Marked.Meeting
