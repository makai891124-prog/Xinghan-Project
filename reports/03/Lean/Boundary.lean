import Replay

/-! Certified passage from nearly exact pair distances to an arbitrary
multi-site fee. The geometric selection of a finite set of interpolation
tests is separate. Here a certificate is a purely Boolean implication. -/
namespace Boundary
open Replay Replay.Hist
variable {X : Type}
abbrev Test (X : Type) := X × X × X

def fail (q : X → Bool) (u : Test X) : Nat :=
  if q u.1 = q u.2.2 ∧ q u.1 ≠ q u.2.1 then 1 else 0

def flips (q : X → Bool) (a b : X) (xs : List X) : Nat :=
  match xs with
  | [] => if q b = q a then 0 else 1
  | x::ys => (if q b = q x then 0 else 1) + flips q a x ys

def perimeter (cs : System X) (a b : X) (xs : List X) : Nat :=
  match xs with
  | [] => d cs b a
  | x::ys => d cs b x + perimeter cs a x ys

def loss (cs : System X) (u : Test X) : Nat :=
  d cs u.1 u.2.1 + d cs u.2.1 u.2.2 - d cs u.1 u.2.2

def certifies (h : Hist X) (a : X) (xs : List X) (ts : List (Test X)) :=
  ∀ q : X → Bool, (∀ t ∈ ts, fail q t = 0) →
    flips q a a xs = 2 * bit (Replay.read q h)

theorem length_bound (q : X → Bool) (a b : X) (xs : List X) :
    flips q a b xs ≤ xs.length + 1 := by
  induction xs generalizing b with
  | nil => rw [flips]; split <;> simp
  | cons x xs ih =>
    rw [flips,List.length_cons]
    have := ih x
    split <;> omega

theorem sum_le {A : Type} (l : List A) (f : A → Nat) {a : A} (ha : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ha with e|e
    · rw [e]; omega
    · have := ih e; omega

theorem one_cut (h : Hist X) (a : X) (xs : List X) (ts : List (Test X))
    (hc : certifies h a xs ts) (q : X → Bool) :
    let f := flips q a a xs
    let p := 2 * bit (Replay.read q h)
    let E := (xs.length+2) * (ts.map (fail q)).sum
    f ≤ p + E ∧ p ≤ f + E := by
  intro f p E
  by_cases z : (ts.map (fail q)).sum = 0
  · have e : f = p := hc q (by
      intro u hu
      have := sum_le ts (fail q) hu
      omega)
    omega
  · have u := Nat.mul_le_mul_left (xs.length+2)
      (show 1 ≤ (ts.map (fail q)).sum by omega)
    rw [Nat.mul_one] at u
    have hf : f ≤ xs.length+1 := length_bound q a a xs
    have hp : p ≤ 2 := by unfold p; cases Replay.read q h <;> decide
    unfold E; omega

theorem d_step (cs : System X) (q : X → Bool) (w : Nat) (a b : X) :
    d ((q,w)::cs) a b = w * (if q a = q b then 0 else 1) + d cs a b := by
  cases ea : q a <;> cases eb : q b <;> simp [d,price,Replay.read,ea,eb,bit,fuse]

theorem route_step (cs : System X) (q : X → Bool) (w : Nat) (a b : X) (xs : List X) :
    perimeter ((q,w)::cs) a b xs = w * flips q a b xs + perimeter cs a b xs := by
  induction xs generalizing b with
  | nil => exact d_step cs q w b a
  | cons x xs ih =>
    rw [perimeter,perimeter,d_step,ih,flips,Nat.mul_add]; omega

theorem defect_step (cs : System X) (q : X → Bool) (w : Nat) (t : Test X) :
    loss ((q,w)::cs) t = 2 * (w * fail q t) + loss cs t := by
  have h := bound cs (point t.1) (point t.2.1) (point t.2.2)
  rw [singleton] at h
  unfold loss
  rw [d_step,d_step,d_step]
  unfold d at *
  cases e : q t.1 <;> cases f : q t.2.1 <;> cases g : q t.2.2 <;>
    simp [fail,e,f,g] <;> omega

theorem losses (cs : System X) (q : X → Bool) (w : Nat) (ts : List (Test X)) :
    (ts.map (loss ((q,w)::cs))).sum =
    2*(w * (ts.map (fail q)).sum) + (ts.map (loss cs)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,defect_step,ih,Nat.mul_add]
    omega

theorem scale_error (f p l w n : Nat) (u : f ≤ p + n*l ∧ p ≤ f + n*l) :
    2*(w*f) ≤ 2*(w*p) + n*(2*(w*l)) ∧ 2*(w*p) ≤ 2*(w*f) + n*(2*(w*l)) := by
  have a := Nat.mul_le_mul_left w u.1
  have b := Nat.mul_le_mul_left w u.2
  rw [Nat.mul_add,Nat.mul_left_comm w n] at a b
  rw [Nat.mul_left_comm n 2]
  omega

theorem certified_bound (cs : System X) (h : Hist X) (a : X) (xs : List X)
    (ts : List (Test X)) (hc : certifies h a xs ts) :
    let p := 2 * price cs h
    let f := perimeter cs a a xs
    let E := (xs.length+2) * (ts.map (loss cs)).sum
    2*f ≤ 2*p + E ∧ 2*p ≤ 2*f + E := by
  induction cs with
  | nil =>
    have z (b : X) (ys : List X) : perimeter [] a b ys = 0 := by
      induction ys generalizing b with
      | nil => rfl
      | cons x ys ih => rw [perimeter,ih]; rfl
    dsimp only
    rw [z,price]; omega
  | cons u cs ih =>
    rcases u with ⟨q,w⟩
    dsimp only at ih ⊢
    have e := scale_error _ _ _ w _ (one_cut h a xs ts hc q)
    rw [route_step,price,losses,Nat.mul_add (xs.length+2)]
    rw [Nat.mul_left_comm w 2] at e
    omega
end Boundary
