import FourteenIndependentFieldsSplit

/-! 每个有解的二值约束只留下逐连通分量整体换号的自由度。只在边表约束的端点使用共同标价。 -/

namespace Xinghan.Joint.IndependentFields

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

variable {r u : V → Bool}


def flatOn (E : List (Edge V)) (h : V → V → Prop) (u : V → Bool) :=
  ∀ x y, (x,y) ∈ E → h x y → u x = u y

def changes (E : List (Edge V)) (h : V → V → Prop) (u : V → Bool) :=
  ∀ x y, (x,y) ∈ E → h x y → u x ≠ u y

noncomputable def freedoms (s : List V) (E : List (Edge V)) (h : V → V → Prop) :=
  acc (switchCube s) (fun u => mark (flatOn E h u))

theorem alternate {a b : Bool} (h : a ≠ b) (c d : Bool) : ((c ^^ a) ≠ (d ^^ b)) ↔ c = d := by
  have r : b = !a := by cases a <;> cases b <;> simp_all
  rw [r]
  cases a <;> simp

theorem translate_constraints {h : V → V → Prop} (k : changes E h t) (r : V → Bool) :
    changes E h (shift t r) ↔ flatOn E h r := by
  exact ⟨fun m x y e u => (alternate (k x y e u) _ _).mp (m x y e u),
    fun m x y e u => (alternate (k x y e u) _ _).mpr (m x y e u)⟩

theorem freedoms_count {h : V → V → Prop} (a : inside s E) (nd : s.Nodup) (k : changes E h t) :
    acc (switchCube s) (fun u => mark (changes E h u)) = freedoms s E h := by
  obtain ⟨q,m,w⟩ := cube_matches s t
  have v : changes E h q := by
    intro x y e i
    rw [w x (a x y e).1,w y (a x y e).2]
    exact k x y e i
  rw [← translate nd m]
  simp only [freedoms,translate_constraints v]

theorem different (a : inside s E) (nd : s.Nodup) (p : V → Bool) :
    crossCount s E p = freedoms s E (fun x y => p x ≠ p y) :=
  freedoms_count (t := p) a nd (fun _ _ _ d => d)

theorem equal (a : inside s E) (nd : s.Nodup) (h : proper E p q) :
    completions s E p = freedoms s E (fun x y => p x = p y) := by
  unfold completions
  simp only [← same]
  exact freedoms_count (t := q) a nd (same.mpr h)

theorem formula (a : inside s E) (nd : s.Nodup) (p : V → Bool) :
    2 ^ E.length * (completions s E p * freedoms s E (fun x y => p x ≠ p y)) =
      4 ^ s.length * slice E p := by
  rw [← different a nd,← two nd]
  exact dual a nd p

theorem mass (a : inside s E) (nd : s.Nodup) (h : proper E p q) :
    2 ^ E.length * (freedoms s E (fun x y => p x = p y) *
      freedoms s E (fun x y => p x ≠ p y)) = 4 ^ s.length * slice E p := by
  rw [← equal a nd h]
  exact formula a nd p

end Xinghan.Joint.IndependentFields
