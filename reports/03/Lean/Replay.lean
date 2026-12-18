import Std

/-! Nonempty histories, arbitrary continuations, and an exact future distance.
Natural weights may be replaced by repeated unit rows. -/
namespace Replay
variable {X : Type}

inductive Hist (X : Type) where
  | point (x : X)
  | join (left right : Hist X)
open Hist

inductive Memory where
  | lo | hi | both
  deriving DecidableEq, Repr
open Memory

def fuse (a b : Memory) : Memory := if a = b then a else both

def read (q : X → Bool) : Hist X → Memory
  | point x => if q x then hi else lo
  | join h g => fuse (read q h) (read q g)

def bit : Memory → Nat
  | both => 1
  | _ => 0

abbrev System (X : Type) := List ((X → Bool) × Nat)
def price : System X → Hist X → Nat
  | [], _ => 0
  | (q,w)::cs, h => w * bit (read q h) + price cs h

theorem sym (a b : Memory) : fuse a b = fuse b a := by
  cases a <;> cases b <;> rfl
theorem assoc (a b c : Memory) : fuse (fuse a b) c = fuse a (fuse b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem idem (a : Memory) : fuse a a = a := by simp [fuse]

theorem local_bound (a b c : Memory) :
    bit (fuse a c) + bit b ≤ bit (fuse a b) + bit (fuse b c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem ext_price (cs : System X) {h g : Hist X} (e : ∀ q, read q h = read q g) :
    price cs h = price cs g := by
  induction cs with
  | nil => rfl
  | cons p cs ih => rcases p with ⟨q,w⟩; rw [price,price,e,ih]

theorem comm (cs : System X) (h g : Hist X) :
    price cs (join h g) = price cs (join g h) :=
  ext_price cs (fun _ => sym _ _)
theorem repeat_price (cs : System X) (h : Hist X) :
    price cs (join h h) = price cs h := ext_price cs (fun _ => idem _)
theorem append_assoc (cs : System X) (h g k : Hist X) :
    price cs (join (join h g) k) = price cs (join h (join g k)) :=
  ext_price cs (fun _ => assoc _ _ _)
theorem singleton (cs : System X) (x : X) : price cs (point x) = 0 := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    rcases p with ⟨q,w⟩
    cases e : q x <;> simp [price,read,bit,e,ih]

theorem bound (cs : System X) (h g k : Hist X) :
    price cs (join h k) + price cs g ≤ price cs (join h g) + price cs (join g k) := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons p cs ih =>
    rcases p with ⟨q,w⟩
    have x := Nat.mul_le_mul_left w (local_bound (read q h) (read q g) (read q k))
    rw [Nat.mul_add,Nat.mul_add] at x
    simp only [price,read]
    omega

theorem increases (cs : System X) (h g : Hist X) :
    price cs h ≤ price cs (join h g) := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons p cs ih =>
    rcases p with ⟨q,w⟩
    have aux (a b : Memory) : bit a ≤ bit (fuse a b) := by cases a <;> cases b <;> decide
    have x := Nat.mul_le_mul_left w (aux (read q h) (read q g))
    exact Nat.add_le_add x ih

def distance (cs : System X) (h g : Hist X) :=
  price cs (join h g) - min (price cs h) (price cs g)

def Close (cs : System X) (h g : Hist X) (n : Nat) :=
  price cs h ≤ price cs g + n ∧ price cs g ≤ price cs h + n

/-- A uniform bound over every continuation is equivalent to checking
the two replay experiments, and to a closed formula. -/
theorem future_iff (cs : System X) (h g : Hist X) (n : Nat) :
    (∀ k, Close cs (join h k) (join g k) n) ↔ distance cs h g ≤ n := by
  unfold Close distance
  constructor
  · intro e
    have a := (e h).2
    have b := (e g).1
    rw [comm cs g h,repeat_price] at a
    rw [repeat_price] at b
    omega
  · intro e k
    have a := bound cs h g k
    have b := bound cs g h k
    rw [comm cs g h] at b
    omega

theorem now (cs : System X) (h g : Hist X) : Close cs h g (distance cs h g) := by
  have a := increases cs h g
  have b := increases cs g h
  rw [comm cs g h] at b
  unfold Close distance
  omega

theorem triangle (cs : System X) (h g k : Hist X) :
    distance cs h k ≤ distance cs h g + distance cs g k := by
  apply (future_iff _ _ _ _).mp
  intro z
  have a := (future_iff cs h g _).mpr (Nat.le_refl _) z
  have b := (future_iff cs g k _).mpr (Nat.le_refl _) z
  unfold Close at *
  omega

theorem same_suffix (cs : System X) (h g z : Hist X) :
    distance cs (join h z) (join g z) ≤ distance cs h g := by
  apply (future_iff _ _ _ _).mp
  intro k
  have e := (future_iff cs h g _).mpr (Nat.le_refl _) (join z k)
  unfold Close at *
  rwa [append_assoc,append_assoc cs g]

theorem equal_forever (cs : System X) (h g : Hist X) :
    (∀ k, price cs (join h k) = price cs (join g k)) ↔
    price cs (join h g) = price cs h ∧ price cs (join h g) = price cs g := by
  have a := increases cs h g
  have b := increases cs g h
  rw [comm cs g h] at b
  have f := future_iff cs h g 0
  simp only [Close,distance,Nat.add_zero, Nat.sub_le_iff_le_add] at f
  constructor
  · intro e
    have x := f.mp (fun k => ⟨Nat.le_of_eq (e k),Nat.le_of_eq (e k).symm⟩)
    omega
  · intro e k
    have x := f.mpr (by omega) k
    omega

/-- An equality of the current prices under two models can hide a
strict difference between their distances on two histories. -/
theorem lift_difference (cs ds : System X) (h g : Hist X)
    (hh : price cs h = price ds h) (hg : price cs g = price ds g) :
    (distance cs h g : Int) - distance ds h g =
    (price cs (join h g) : Int) - price ds (join h g) := by
  have a := increases cs h g
  have b := increases ds h g
  unfold distance
  omega

def d (cs : System X) (a b : X) := price cs (join (point a) (point b))

theorem unit_distance (cs : System X) (a b : X) :
    distance cs (point a) (point b) = d cs a b := by
  simp [distance,singleton,d]

theorem triple (cs : System X) (a b x : X) :
    2 * price cs (join (join (point a) (point b)) (point x)) =
    d cs a b + d cs a x + d cs b x := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    rcases p with ⟨q,w⟩
    unfold d at *
    cases ha : q a <;> cases hb : q b <;> cases hx : q x <;>
      simp [price,read,ha,hb,hx,fuse,bit] <;> omega

/-- Zero extra price for inserting x is stable under every future history. -/
theorem between (cs : System X) (a b x : X) :
    let h := join (point a) (point b)
    (∀ k, price cs (join h k) = price cs (join (join h (point x)) k)) ↔
    d cs a x + d cs b x = d cs a b := by
  intro h
  rw [equal_forever]
  have e : price cs (join h (join h (point x))) = price cs (join h (point x)) :=
    ext_price cs (by intro q; simp only [read,← assoc,idem])
  have f := triple cs a b x
  change 2 * price cs (join h (point x)) = price cs h + d cs a x + d cs b x at f
  change _ ↔ _ = price cs h
  omega
end Replay
