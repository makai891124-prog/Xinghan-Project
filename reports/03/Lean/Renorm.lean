import Std

/-! Discrete part of the equal-branch construction.
No norm is used to define the two substitutions or the counter.
Lengths, angles and limits are used only in the separate paper proof. -/
namespace Renorm
abbrev V := Int × Int
def scale (n : Int) (v : V) : V := (n*v.1,n*v.2)
def turn (v : V) : V := (-v.2,v.1)
def plus (v : V) : V := (2*v.1-v.2,2*v.2+v.1)
def minus (v : V) : V := (2*v.1+v.2,2*v.2-v.1)
def one : V := (1,0)
def advance (v : V) : V := (3*v.1-4*v.2,3*v.2+4*v.1)
def square (v : V) := v.1^2 + v.2^2

theorem turn_twice (v : V) : turn (turn v) = scale (-1) v := by
  simp [turn,scale]
theorem intertwine (v : V) :
    plus (minus v) = scale 5 v ∧ minus (plus v) = scale 5 v ∧
    plus (plus v) = advance v := by
  simp [plus,minus,scale,advance]; omega
theorem grow (v : V) : square (plus v) = 5*square v ∧
    square (minus v) = 5*square v := by
  simp only [square,plus,minus]; grind

def orbit : Nat → V
  | 0 => one
  | n+1 => advance (orbit n)

def tr (n : Nat) := 2*(orbit n).1

theorem recurrence (n : Nat) : tr (n+2) = 6 * tr (n+1) - 25 * tr n := by
  simp only [tr,orbit,advance]
  omega

theorem residue (n : Nat) : tr (n+1) % 5 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [recurrence]; omega

theorem no_period (n : Nat) : orbit (n+1) ≠ scale (5^(n+1)) one := by
  intro e
  have h := residue n
  unfold tr at h
  rw [e,scale,one,Int.pow_succ] at h
  simp at h
  omega

/-- Mirror cost balance and integer repetition imply invariance along
the orbit after compensating for its scale. -/
theorem conserved (f : V → Int) (bal : ∀ v, f (plus v) = f (minus v))
    (hom : ∀ v, f (scale 5 v) = 5*f v) (v : V) :
    f (advance v) = 5*f v := by
  rw [← (intertwine v).2.2,bal,(intertwine v).2.1,hom]

def substitute (p m : V → V) (f : V → Nat) : Nat → V → Nat
  | 0, v => f v
  | n+1, v => substitute p m f n (p v) + substitute p m f n (m v)

def run (p m : V → V) : List Bool → V → V
  | [],v => v
  | b::l,v => run p m l (if b then p v else m v)

def strings : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (strings n).map (List.cons true) ++ (strings n).map (List.cons false)

theorem count (n : Nat) : (strings n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [strings,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ]; omega

theorem expansion (p m : V → V) (f : V → Nat) (n : Nat) (v : V) :
    substitute p m f n v = ((strings n).map (fun w => f (run p m w v))).sum := by
  induction n generalizing v with
  | zero => simp [substitute,strings,run]
  | succ n ih =>
    simp [substitute,ih,strings,List.map_append,List.map_map,Function.comp_def,run]

theorem expansion_scale (w : List Bool) (v : V) :
    square (run plus minus w v) = 5^w.length * square v := by
  induction w generalizing v with
  | nil => simp [run]
  | cons b w ih =>
    cases b <;> simp [run,ih,grow,Int.pow_succ,Int.mul_assoc]

/-- One forward copy instead of two leaves a period-two obstruction. -/
def east (v : V) : V := (v.1-v.2,v.2+v.1)
def west (v : V) : V := (v.1+v.2,v.2-v.1)
def base (v : V) := v.1.natAbs + v.2.natAbs
def fee := substitute east west base

theorem flip2 (v : V) :
    base (east (east v)) = 2*base v ∧ base (east (west v)) = 2*base v ∧
    base (west (east v)) = 2*base v ∧ base (west (west v)) = 2*base v := by
  simp only [base,east,west]; omega

theorem two_steps (n : Nat) (v : V) : fee (n+2) v = 8 * fee n v := by
  unfold fee
  induction n generalizing v with
  | zero =>
    obtain ⟨a,b,c,d⟩ := flip2 v
    simp only [substitute,a,b,c,d]; omega
  | succ n ih =>
    rw [substitute,ih,ih]
    conv => rhs; rw [substitute]
    omega

theorem oscillates (n : Nat) :
    fee (2*n) (1,1) = 2 * fee (2*n) one ∧
    fee (2*n+1) (1,1) = fee (2*n+1) one ∧
    fee (2*n) one > 0 ∧ fee (2*n+1) one > 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,
        show 2*n+2+1=2*n+1+2 by omega,two_steps,two_steps,
        two_steps (2*n+1),two_steps (2*n+1)]
    omega
end Renorm

