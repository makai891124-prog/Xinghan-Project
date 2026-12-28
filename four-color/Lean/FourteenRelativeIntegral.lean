import FourteenRelativeLocal

/-! 将相对选择直接积分成顶点上的绝对选择。可以指定任意顶点作零点。 -/

namespace Xinghan.Joint.Relative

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

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint.StripFlow (sheet)
open Xinghan.Joint.SignField (report)
variable {μ h k₁ : V → Bool} {F R J : V → V → Prop} {g g₁ : V → Color}
  {p : V → Int} {A B : V → Prop} {C : (V → Prop) → (V → Prop) → Prop}

theorem potential (d : exact_table G fs) (f : validFaces G fs) (a : localRule G fs μ F)
    (z : V) : ∃ p : V → Int, p z = 0 ∧ ∀ x y, G.edge x y → p y - p x = pulse μ F x y := by
  obtain ⟨p,h⟩ := d 0 _ (backwards a) (closed a f)
  refine ⟨fun i => p i - p z,by simp,fun x y e => ?_⟩
  obtain ⟨k,t⟩ := h x y e
  dsimp only
  omega

theorem odd_step {a b : Bool} (h : a ≠ b) : one b - one a = 1 ∨ one b - one a = -1 := by
  have u := Bool.eq_false_or_eq_true a
  have k := Bool.eq_false_or_eq_true b
  unfold one
  grind only

theorem lift (d : exact_table G fs) (f : validFaces G fs) (a : localRule G fs μ F)
    (z : V) : ∃ h, h z = false ∧ realizes G μ F h := by
  obtain ⟨p,i,t⟩ := potential d f a z
  refine ⟨fun x => parity (p x),by simp [i,parity],?_,?_⟩
  · intro x y e n
    have u := t x y e
    have l : ¬ F x y := fun j => a.only _ _ e j n
    rw [pulse,ite_eq_right l] at u
    exact congrArg parity (show p x = p y from by omega)
  intro x y e
  have u := t x y e
  simp only [parity,ne_eq,decide_eq_decide]
  by_cases k : F x y
  · have l := odd_step (a.only _ _ e k)
    rw [pulse,ite_eq_left k] at u
    exact iff_of_true k (by omega)
  rw [pulse,ite_eq_right k] at u
  exact iff_of_false k (by omega)

theorem restrict (f : validFaces G fs) (t : realizes G μ F h) : localRule G fs μ F := by
  constructor
  · intro x y e
    rw [t.2 _ _ e,t.2 _ _ (G.symm e),ne_comm]
  · exact fun i j e u k => (t.2 i j e).mp u (t.1 i j e k)
  intro x y z u a b
  obtain ⟨e,f,k⟩ := tri_edges f u
  rw [t.2 _ _ e,t.2 _ _ (G.symm k),t.1 _ _ f (bit_unique a b)]

theorem equivalence (m : sheet G v Y fs) (z : V) :
    localRule (cut G v) fs μ F ↔ ∃ h, h z = false ∧ realizes (cut G v) μ F h :=
  ⟨fun a => lift (StripFlow.integral m) m.shortest.1.1 a z,
   fun ⟨_,_,t⟩ => restrict m.shortest.1.1 t⟩

end Xinghan.Joint.Relative
