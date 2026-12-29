import FifteenPortsAngles

/-!
把转向和总和当作三值线性读数。在原有读数全为零的变化中能撬动一个新读数，就能独立指定它。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}

abbrev Form (E : Type) := (E → P) → P
variable {L R : List (Form E)} {h : Form E}

def mix (x y : E → P) (i : P) : E → P := fun a => x a + i*y a

def Linear (h : Form E) := ∀ x y i, h (mix x y i) = h x + i*h y

def Supported (s : List E) (h : Form E) :=
  ∀ x y : E → P,(∀ a∈s,x a=y a) → h x=h y

def code (L : List (Form E)) (x : E → P) : List P := L.map (fun h => h x)

def Free (L : List (Form E)) :=
  ∀ w : List P, w.length=L.length → ∃ x, code L x=w

def Basis (s : List E) (L : List (Form E)) :=
  Free L ∧ ∀ h∈L,Linear h ∧ Supported s h

theorem set_one (j : P) (w : i≠.z) (p : P) : ∃ k : P,j+k*i=p := by
  cases i with
  | z => contradiction
  | a => exact ⟨p + -j, by cases p <;> cases j <;> rfl⟩
  | b => exact ⟨-(p + -j), by cases p <;> cases j <;> rfl⟩

theorem empty_basis (s : List E) : Basis s [] := by
  constructor
  · intro w h
    cases w with
    | nil => exact ⟨bare,rfl⟩
    | cons => simp at h
  · simp

theorem code_eq (p : Basis s L) (x : E → P) (i : P)
    (q : ∀ u∈L,u y=.z) : code L (mix x y i)=code L x := by
  apply List.map_congr_left
  intro u m
  change u (mix x y i) = u x
  rw [(p.2 _ m).1, q _ m]
  simp

theorem insert_form (p : Basis s L) (a : Linear h) (b : Supported s h)
    (q : ∀ u∈L,u y=.z) (w : h y≠.z) : Basis s (h::L) := by
  constructor
  · intro z hz
    cases z with
    | nil => simp at hz
    | cons i t =>
      obtain ⟨x,hx⟩ := p.1 t (Nat.succ.inj hz)
      obtain ⟨k,hk⟩ := set_one (h x) w i
      refine ⟨mix x y k,?_⟩
      change h (mix x y k)::code L (mix x y k)=i::t
      rw [a,hk,code_eq p x k q,hx]
  · intro u m
    rcases List.mem_cons.mp m with rfl|t
    · exact ⟨a,b⟩
    · exact p.2 _ t

theorem linear_total (v : Star E) : Linear (total v) := by
  intro x y i
  unfold total mix
  rw [twist (x v.1),twist (x v.1+x v.2.1),← distpr,← distpr]

theorem linear_turn (v : Star E) : Linear (turn v) := by
  intro x y i
  have m : -(i*y v.2.1)=i*(-y v.2.1) := by cases i <;> cases y v.2.1 <;> rfl
  unfold turn mix
  rw [invp,m,twist (x v.1),← distpr]

theorem support_three (m : v∈f) [DecidableEq E] :
    Supported (names f) (total v) ∧ Supported (names f) (turn v) := by
  obtain ⟨a,b,c⟩ := all_edges f _ m
  constructor <;> intro x y h
  · rw [total,total,h _ (in_names.mpr a),h _ (in_names.mpr b),h _ (in_names.mpr c)]
  · rw [turn,turn,h _ (in_names.mpr a),h _ (in_names.mpr b)]

end Xinghan.Marked.Ports
