import FifteenWheelCircle

/-!
把一列分为九种次数搭配，并按上下两条真实边的分法加权。只要一个回返成立，点数自动闭合，每列每类也不会超出两点。
-/
namespace Xinghan.Marked.Wheel

abbrev Word := List Letter

/-- Sum over 0, 1 or 2 rail dots, with d+1 possible physical splits,
    and 0, 1 or 2 rung dots, with a single address. -/
def column (f : Letter → Nat) :=
  f (0,0)+f (0,1)+f (0,2)+
    2*(f (1,0)+f (1,1)+f (1,2))+
    3*(f (2,0)+f (2,1)+f (2,2))

def census : Nat → (Word → Nat) → Nat
  | 0,f => f []
  | n+1,f => census n (fun w => column (fun l => f (l::w)))

theorem col_add (f g : Letter → Nat) :
    column (fun l => f l+g l)=column f+column g := by simp only [column];omega

theorem census_add (n : Nat) (f g : Word → Nat) :
    census n (fun w => f w+g w)=census n f+census n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [census,census,census,← ih]
    exact congrArg (census n) (funext fun _ => col_add _ _)

theorem census_scale (n k : Nat) (f : Word → Nat) :
    census n (fun w => k*f w)=k*census n f := by
  induction k with
  | zero =>
    simp only [Nat.zero_mul]
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  | succ k ih =>
    simp only [Nat.succ_mul,census_add,ih]

theorem census_total (n : Nat) (f g h : Word → Nat) (a b c : Nat) :
    census n (fun w => a*f w+b*g w+c*h w) =
    a*census n f+b*census n g+c*census n h := by
  rw [census_add,census_add,census_scale,census_scale,census_scale]

theorem census_eq {n} {f g : Word → Nat} (h : ∀ w, w.length=n → f w=g w) :
    census n f=census n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [census,census]
    apply ih
    intro w l
    exact congrArg column (funext fun x => h (x::w) (by simp [l]))

theorem subtract (n : Nat) : census (n+1) solo + 2*census (n+1) twin =
    census (n+1) fixed := by
  rw [← census_scale,← census_add]
  apply census_eq
  intro w l
  exact exact_sub (by intro z;rw [z] at l;simp at l)

abbrev Trio := Nat × Nat × Nat
def single (w : Word) (j : Nat) (i : Nat) :=
  (decide (flow w i=some j)).toNat

def double (w : Word) (j k : Nat) (a b : Nat) :=
  (decide (flow w a=some j) && decide (flow w b=some k)).toNat

def spread (n : Nat) (f : Word → Nat → Nat) : Trio :=
  (census n (fun w => f w 0), census n (fun w => f w 1), census n (fun w => f w 2))

def M (t : Trio) : Trio :=
  (3*t.1+4*t.2.1+5*t.2.2,t.1+2*t.2.1+3*t.2.2,t.2.1+t.2.2)

def B (t : Trio) : Trio := (2*t.1+t.2.2,t.2.1,t.1)

def applyN (f : Trio → Trio) : Nat → Trio → Trio
  | 0,t => t
  | n+1,t => f (applyN f n t)

def tr (f : Trio → Trio) (n : Nat) :=
  (applyN f n (1,0,0)).1+(applyN f n (0,1,0)).2.1+(applyN f n (0,0,1)).2.2

end Xinghan.Marked.Wheel
