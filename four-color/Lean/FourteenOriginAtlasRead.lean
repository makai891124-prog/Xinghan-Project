import FourteenOriginAtlasSpace

/-! 沿有限支撑表直接读遇到的第一条边。局部一致保证换访问次序也读回同一个符号。 -/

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

variable {A : Space G}

noncomputable def collect (A : Space G) (x : V) : List V → Color
  | [] => (false,false)
  | y::ys => if e : G.edge x y then (pair (A x y e)).1 else collect A x ys

noncomputable def decode (A : Space G) (s : List V) : V → Color := fun x => collect A x s

def normalized (G : Graph V) (f : V → Color) :=
  ∀ x, (∀ y, ¬G.edge x y) → f x = (false,false)

theorem absent (A : Space G) (s : List V) (e : ∀ y, ¬G.edge x y) :
    collect A x s = (false,false) := by
  induction s with
  | nil => rfl
  | cons y ys ih => simp [collect,e y,ih]

theorem found (j : joined A) (h : G.edge x y) (m : y ∈ s) :
    collect A x s = (pair (A x y h)).1 := by
  induction s with
  | nil => cases m
  | cons v t ih =>
    by_cases z : G.edge x v
    · rw [collect,dite_eq_left z]
      exact j x v y z h
    rw [collect,dite_eq_right z]
    rcases List.mem_cons.mp m with rfl|m
    · exact False.elim (z h)
    exact ih m

theorem read (n : Supports G s) (j : joined A) (x : V) : cluster A x (decode A s x) :=
  fun _ h => (found j h (n.2 _ _ h).2).symm

theorem valid (n : Supports G s) (a : coherent A) : Proper G.edge (decode A s) :=
  fun x y h => different a.1 h (read n a.2 x) (read n a.2 y)

theorem isolated (A : Space G) (s : List V) : normalized G (decode A s) :=
  fun _ e => absent A s e

theorem decode_encode (n : Supports G s) (h : Proper G.edge f) (e : normalized G f) :
    decode (encode G f) s = f := by
  funext x
  by_cases a : ∃ y, G.edge x y
  · obtain ⟨y,m⟩ := a
    rw [← read n (encode_ok h).2 x y m,encode_pair h]
  have k (y) : ¬G.edge x y := fun u => a ⟨y,u⟩
  exact (isolated _ s x k).trans (e x k).symm

theorem encode_decode (n : Supports G s) (a : coherent A) :
    encode G (decode A s) = A := by
  funext x y h
  apply MovingOrigin.one_to_one
  rw [encode_pair (valid n a),← read n a.2 x y h,← read n a.2 y x (G.symm h),opposite a.1 h]

theorem order_free (n : Supports G s) (m : Supports G l) (j : joined A) :
    decode A s = decode A l := by
  funext x
  by_cases a : ∃ y, G.edge x y
  · obtain ⟨_,e⟩ := a
    exact unique e (read n j x) (read m j x)
  have k (y) : ¬G.edge x y := fun u => a ⟨y,u⟩
  exact (isolated _ s x k).trans (isolated _ l x k).symm

end Xinghan.Joint.OriginAtlas
