import FifteenSpanFlow

/-!
同一套核心中九种非零有序对都能读到。三个物理列逐边解出一份边色，另三个可以解出另一份。两个物理列总有共同的零行。
-/
namespace Xinghan.Marked.Contact.Span
open Q

open Edge
variable {n : Nat}

theorem cast_live (w : Word n) (e : Edge n) : (cast w e).1 ≠ 0 ∧ (cast w e).2 ≠ 0 := by
  cases e with
  | central a =>
    have h : ∀ t : Core, (core t).1 ≠ 0 ∧ (core t).2 ≠ 0 := by decide
    exact h a
  | next i h => exact ⟨no_dark _ _,no_dark _ _⟩

theorem full (x y : Q) (a : x ≠ 0) (b : y ≠ 0) : ∃ e, core e=(x,y) := by
  cases x with
  | dark => exact (a rfl).elim
  | exp i =>
    cases y with
    | dark => exact (b rfl).elim
    | exp j₀ => cases i <;> cases j₀ <;> decide

def side (b : Bool) (x : Pair) := if b then x.2 else x.1
def second (b : Bool) : Core := if b then 25 else 19
def third (b : Bool) : Core := if b then 29 else 31

theorem formula (x : Pair) (b : Bool) :
    shade (j x (core (third b))) (j x (core (second b))) (j x (core 4)) = side b x := by
  rcases x with ⟨_|(_|_|_),_|(_|_|_)⟩ <;> cases b <;> decide

theorem recover_three (w : Word n) (b : Bool) (e : Edge n) :
    project3 (table w) (central (third b)) (central (second b)) (central 4) e =
      side b (cast w e) := formula _ _

theorem works (w : Word n) (b : Bool) :
    ok3 (table w) (central (third b)) (central (second b)) (central 4) := by
  intro e
  apply (uneven_iff _ _ _).mpr
  change project3 (table w) _ _ _ e ≠ 0
  rw [recover_three]
  cases b
  · exact (cast_live _ _).1
  exact (cast_live _ _).2

def painted (w : Word n) (b : Bool) :=
  ink3 (table w) (central (third b)) (central (second b)) (central 4)

theorem correct3 {w : Word n} {fs : List (Star (Edge n))} (h : parity (table w) fs) (b : Bool) :
    Proper fs (painted w b) := read3 h (works _ _)

/-- Two prescribed nonzero coefficients forbid at most two of the three choices. -/
theorem simultaneous {x y : Q} (a : x≠0) (b : y≠0) :
    ∃ p : P, echo (α₂*(exp p*x))=1 ∧ echo (α₂*(exp p*y))=1 := by
  cases x with
  | dark => exact (a rfl).elim
  | exp i =>
    cases y with
    | dark => exact (b rfl).elim
    | exp j₀ =>
      cases i <;> cases j₀ <;> first | exact ⟨.z,by decide⟩ | exact ⟨.a,by decide⟩ | exact ⟨.b,by decide⟩

theorem zero_two (w : Word n) (a b : Edge n) :
    ∃ c : Core, table w (central c) a=false ∧ table w (central c) b=false := by
  obtain ⟨u,v⟩ := cast_live w a
  obtain ⟨r,s⟩ := cast_live w b
  obtain ⟨i,g,k⟩ := simultaneous u r
  obtain ⟨j₀,m,p⟩ := simultaneous v s
  obtain ⟨c,h⟩ := full _ _ (exp_nz i) (exp_nz j₀)
  refine ⟨c,?_,?_⟩
  · change j (core c) (cast w a)=false
    simp [h,j,echo_add,g,m,Ne.symm one_nz]
  change j (core c) (cast w b)=false
  simp [h,j,echo_add,k,p,Ne.symm one_nz]

theorem exactly_three {w : Word n} {fs : List (Star (Edge n))}
    (h : parity (table w) fs) (all : ∀ c : Core, occurs fs (central c)) :
    (∀ b, Proper fs (painted w b)) ∧
    ∀ a b (f : Bool → Bool → P), ¬ Proper fs (fun x => f (table w x a) (table w x b)) := by
  refine ⟨correct3 h,fun a b f => ?_⟩
  obtain ⟨c,x,y⟩ := zero_two w a b
  exact fail_two h (all c) x y f

end Xinghan.Marked.Contact.Span
