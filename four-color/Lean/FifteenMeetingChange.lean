import FifteenMeetingTrace

/-!
只翻一个地点的分组。先删去它检查其余居中边能否交替标号。新接上的邻点若在同一块中，它们的相对标签不依赖这块的朝向。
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

def sides (p : S → Bool) (i j : S) := p i ^^ p j
noncomputable def toggle (p : S → Bool) (u i : S) := if i=u then !p u else p i
def Core (G : Graph S) (p : S → Bool) (u i j : S) :=
  G.edge i j ∧ i≠u ∧ j≠u ∧ p i=p j

def New (G : Graph S) (p : S → Bool) (u i : S) := G.edge u i ∧ p u ≠ p i

def Good (G : Graph S) (p : S → Bool) (u : S) (q : S → Bool) :=
  ∀ i j, Core G p u i j → q i ≠ q j

def Piece (G : Graph S) (p : S → Bool) (u : S) :=
  Compass.Reach (Core G p u) (fun _ _ => false)

theorem core_reverse (G : Graph S) (p : S → Bool) (u : S) : Compass.BothWays (Core G p u) :=
  fun _ _ t => ⟨G.symm t.1,t.2.2.1,t.2.1,t.2.2.2.symm⟩

theorem kept (h : Core G p u i j) :
    Middle G (sides (toggle p u)) i j :=
  ⟨h.1,by simp [sides,toggle,h.2.1,h.2.2.1,h.2.2.2]⟩

theorem retied (e : G.edge u i) :
    Middle G (sides (toggle p u)) u i ↔ New G p u i := by
  have d := Moving.irreflexive G _ _ e
  simp only [Middle,New,sides,zero,toggle,ite_eq_left,ite_eq_right (Ne.symm d)]
  cases p u <;> cases p i <;> simp

theorem outside (e : Middle G (sides (toggle p u)) i j) (x : i≠u) (y : j≠u) :
    Core G p u i j := by
  refine ⟨e.1,x,y,?_⟩
  have t : toggle p u i = toggle p u j := (zero _ _).mp e.2
  simpa [toggle,x,y] using t

theorem separation (g : Good G p u q) (h : Good G p u r)
    (e : Piece G p u i j) : (q i ^^ q j) = (r i ^^ r j) := by
  have k : (q i ^^ r i) = (q j ^^ r j) := by
    obtain ⟨_,t⟩ := e
    induction t with
    | stay => rfl
    | next _ m ih =>
      rw [ih,← zero,xor4,(one _ _).mpr (g _ _ m),(one _ _).mpr (h _ _ m),Bool.xor_self]
  exact (zero _ _).mp (by rw [xor4,k,Bool.xor_self])

def Compatible (G : Graph S) (p : S → Bool) (u : S) (q : S → Bool) :=
  ∀ i j, New G p u i → New G p u j → Piece G p u i j → q i=q j

end Xinghan.Marked.Meeting
