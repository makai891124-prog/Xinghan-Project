import Std

/-! Two obstructions to inference from binary comparisons.
All temporal repetitions below are additive observations of the same data.
Only the finite ordered-ring part of the Euclidean argument is formalized. -/
namespace Obstruction

abbrev Site := Fin 5
def A : Site := 0
def B : Site := 1
def C : Site := 2
def D : Site := 3
def O : Site := 4
abbrev Cut := Site → Bool
abbrev Meter := List Cut
abbrev Table := Site → Site → Nat

def charge : Meter → Table
  | [], _, _ => 0
  | q :: rest, x, y => (if q x = q y then 0 else 1) + charge rest x y

theorem charge_append (l r : Meter) (x y : Site) :
    charge (l ++ r) x y = charge l x y + charge r x y := by
  induction l with
  | nil => simp [charge]
  | cons a l ih => simp [charge, ih, Nat.add_assoc]

def pair (a b : Site) (u : Bool) : Cut :=
  fun x => if x = O then u else decide (x = a ∨ x = b)

def isolated (a : Site) : Cut := fun x => decide (x = a)

def abab (a b c d : Site) (q : Cut) : Bool :=
  (q a == q c) && (q b == q d) && (q a != q b)

/- A new probe O may choose an independent bit for each old cut in each frame. -/
def crossing (u v w : Bool) : Meter := [pair B C u, pair C D v, pair B D w]

theorem crossing_slack : ∀ u v w : Bool,
    let m := charge (crossing u v w)
    m A O + m O C + m B O + m O D = m A C + m B D + 2 := by decide

def stream : List (Bool × Bool × Bool) → Meter
  | [] => []
  | (u,v,w) :: rest => crossing u v w ++ stream rest

theorem stream_slack (l : List (Bool × Bool × Bool)) :
    let m := charge (stream l)
    m A O + m O C + m B O + m O D = m A C + m B D + 2*l.length := by
  induction l with
  | nil => decide
  | cons t l ih =>
    obtain ⟨u,v,w⟩ := t
    have hs := crossing_slack u v w
    simp only [stream, List.length_cons, charge_append] at *
    omega

theorem no_shared_probe (l : List (Bool × Bool × Bool)) (hl : 0 < l.length) :
    let m := charge (stream l)
    ¬ (m A O + m O C = m A C ∧ m B O + m O D = m B D) := by
  have hs := stream_slack l
  dsimp only at *
  omega

/- Two generators of a symmetric five-site family. -/
def taxi : Meter := [pair B C false, pair B C true, pair C D false, pair C D true]
def star : Meter := [isolated A, isolated B, isolated C, isolated D]

theorem taxi_rim : taxi.any (abab A B C D) = false := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem star_every_order : ∀ a b c d : Site, a ≠ c → b ≠ d →
    star.any (abab a b c d) = false := by decide

theorem star_between : ∀ x y : Site, x ≠ y →
    charge star x O + charge star O y = charge star x y := by decide

def median_site (a b c : Site) : Site :=
  if a = b then a else if a = c then a else if b = c then b else O

def vote (x y z : Bool) : Bool := (x && y) || (x && z) || (y && z)

set_option maxHeartbeats 1000000 in
theorem star_majority : ∀ a b c : Site,
    star.all (fun q => q (median_site a b c) == vote (q a) (q b) (q c)) = true := by decide

def rot (x : Site) : Site :=
  if x = A then B else if x = B then C else if x = C then D else if x = D then A else O

theorem rotation : (rot O = O) ∧ (rot A = B) ∧ (rot B = C) ∧ (rot C = D) ∧ (rot D = A) ∧
    ∀ x : Site, rot (rot (rot (rot x))) = x := by decide

def family (t s : Nat) : Table := fun x y => t * charge taxi x y + s * charge star x y
def edge (t s : Nat) := 2*t + 2*s
def diag (t s : Nat) := 4*t + 2*s
def radius (t s : Nat) := 2*t + s

theorem rotation_isometry (t s : Nat) (x y : Site) :
    family t s (rot x) (rot y) = family t s x y := by
  have hi : ∀ a b : Site, charge taxi (rot a) (rot b) = charge taxi a b ∧
      charge star (rot a) (rot b) = charge star a b := by decide
  simp [family, (hi x y).1, (hi x y).2]

def delay (d : Table) : Nat → Table
  | 0, _, _ => 0
  | n+1, x, y => d x y + delay d n (rot x) (rot y)

theorem delay_eq (t s n : Nat) (x y : Site) :
    delay (family t s) n x y = n * family t s x y := by
  induction n generalizing x y with
  | zero => simp [delay]
  | succ n ih => rw [delay, ih, rotation_isometry, Nat.succ_mul, Nat.add_comm]

theorem delay_family (t s n : Nat) :
    delay (family t s) n = family (n*t) (n*s) := by
  funext x y
  rw [delay_eq]
  simp [family, Nat.left_distrib, Nat.mul_assoc]

def layout (m : Table) (e h r : Nat) : Prop :=
  m A B = e ∧ m B C = e ∧ m C D = e ∧ m D A = e ∧ m A C = h ∧ m B D = h ∧
  m A O = r ∧ m B O = r ∧ m C O = r ∧ m D O = r

theorem family_layout (t s : Nat) : layout (family t s) (edge t s) (diag t s) (radius t s) := by
  have ht : layout (charge taxi) 2 4 2 := by unfold layout; decide
  have hs : layout (charge star) 2 2 1 := by unfold layout; decide
  unfold layout at *
  simp only [family, edge, diag, radius]
  rcases ht with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  rcases hs with ⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩
  simp [*, Nat.mul_comm]

theorem shared_midpoint (t s : Nat) :
    let m := family t s
    m A O + m O C = m A C ∧ m B O + m O D = m B D ∧
    m A O = m O C ∧ m B O = m O D := by
  have h := family_layout t s
  have hs : ∀ a b : Site, charge taxi a b = charge taxi b a ∧
      charge star a b = charge star b a := by decide
  have he (x : Site) : family t s O x = family t s x O := by
    simp [family, (hs O x).1, (hs O x).2]
  simp only [he]
  unfold layout diag radius at h
  omega

/- Two complementary inequalities for any list of real-like coordinates. -/
open Lean.Grind
section
variable {R : Type} [CommRing R]
attribute [local instance] Semiring.natCast

def sq : List (Site → R) → Site → Site → R
  | [], _, _ => 0
  | f :: fs, x, y => (f x - f y)^2 + sq fs x y

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem quadrilateral (fs : List (Site → R)) :
    sq fs A C + sq fs B D ≤ sq fs A B + sq fs B C + sq fs C D + sq fs D A := by
  induction fs with
  | nil => simp only [sq]; grind
  | cons f fs ih =>
    have hr : 0 ≤ (f A - f B + f C - f D)^2 := OrderedRing.sq_nonneg
    simp only [sq]
    grind

theorem centered (fs : List (Site → R)) :
    sq fs A B + sq fs B C + sq fs C D + sq fs D A + sq fs A C + sq fs B D ≤
    4 * (sq fs A O + sq fs B O + sq fs C O + sq fs D O) := by
  induction fs with
  | nil => simp only [sq]; grind
  | cons f fs ih =>
    have hr : 0 ≤ (f A + f B + f C + f D - 4*f O)^2 := OrderedRing.sq_nonneg
    simp only [sq]
    grind

def realizes (fs : List (Site → R)) (m : Table) : Prop :=
  ∀ x y, sq fs x y = ((m x y ^ 2 : Nat) : R)

theorem necessary {m : Table} {e h r : Nat} (hl : layout m e h r) (hm : h = 2*r)
    (fs : List (Site → R)) (he : realizes fs m) : h^2 = 2*e^2 := by
  obtain ⟨ab,bc,cd,da,ac,bd,ao,bo,co,do'⟩ := hl
  have hq := quadrilateral fs
  have hc := centered fs
  unfold realizes at he
  simp only [he, ab,bc,cd,da,ac,bd,ao,bo,co,do'] at hq hc
  have hq' : h^2 + h^2 ≤ e^2 + e^2 + e^2 + e^2 := by
    apply OrderedRing.le_of_natCast_le_natCast (R := R)
    simp only [Semiring.natCast_add]
    exact hq
  have hc' : e^2 + e^2 + e^2 + e^2 + h^2 + h^2 ≤ 4*(r^2 + r^2 + r^2 + r^2) := by
    apply OrderedRing.le_of_natCast_le_natCast (R := R)
    simp only [Semiring.natCast_add, Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast 4]
    exact hc
  have hh : h^2 = 4*r^2 := by rw [hm, Nat.mul_pow]
  omega

theorem calibration (t s : Nat) (fs : List (Site → R)) (he : realizes fs (family t s)) :
    s^2 = 2*t^2 := by
  have hm : diag t s = 2 * radius t s := by unfold diag radius; omega
  have h := necessary (family_layout t s) hm fs he
  have hi : (diag t s)^2 + 4*s^2 = 2 * (edge t s)^2 + 8*t^2 := by
    unfold diag edge
    grind
  omega
end

theorem even_square (a : Nat) (h : a^2 % 2 = 0) : a % 2 = 0 := by
  rw [Nat.pow_two,Nat.mul_mod] at h
  have hp : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases hp with h0 | h1
  · exact h0
  · rw [h1] at h
    contradiction

theorem irrational_ratio (a b : Nat) (h : a^2 = 2 * b^2) : a = 0 ∧ b = 0 := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    have ha : a % 2 = 0 := even_square a (by omega)
    let c := a / 2
    have hc : a = 2*c := by unfold c; omega
    have hs : a^2 = 4*c^2 := by rw [hc,Nat.mul_pow]
    have h' : b^2 = 2*c^2 := by omega
    by_cases hb : b = 0
    · subst b
      simp at h
      exact ⟨h, rfl⟩
    · have hle : c < b := by
        apply Nat.lt_of_not_ge
        intro hge
        have hs' := Nat.pow_le_pow_left hge 2
        have hb' : 0 < b^2 := Nat.pow_pos (by omega)
        omega
      obtain ⟨b0, _⟩ := ih c hle b h'
      contradiction

section
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R]

theorem integer_layout_impossible {m : Table} {e h r : Nat} (hl : layout m e h r)
    (hm : h = 2*r) (hp : 0 < e) (fs : List (Site → R)) : ¬ realizes fs m := by
  intro hreal
  obtain ⟨_,he⟩ := irrational_ratio h e (necessary hl hm fs hreal)
  omega

/- E, H, U and K denote squared side, diagonal, radius and distortion.
   For the lower bounds only one direction of each estimate is needed. -/
theorem distortion_bounds (fs : List (Site → R)) (E H U K : R)
    (hab : E ≤ sq fs A B ∧ sq fs A B ≤ K*E)
    (hbc : E ≤ sq fs B C ∧ sq fs B C ≤ K*E)
    (hcd : E ≤ sq fs C D ∧ sq fs C D ≤ K*E)
    (hda : E ≤ sq fs D A ∧ sq fs D A ≤ K*E)
    (hac : H ≤ sq fs A C) (hbd : H ≤ sq fs B D)
    (hao : sq fs A O ≤ K*U) (hbo : sq fs B O ≤ K*U)
    (hco : sq fs C O ≤ K*U) (hdo : sq fs D O ≤ K*U) :
    2*H ≤ 4*(K*E) ∧ 4*E+2*H ≤ 16*(K*U) := by
  have hq := quadrilateral fs
  have hc := centered fs
  grind

def chart (a b c d : R) (x : Site) : R :=
  if x = A then a else if x = B then b else if x = C then c else if x = D then d else 0

def lifted (a z : R) : List (Site → R) :=
  [chart a 0 (-a) 0, chart 0 a 0 (-a), chart z (-z) z (-z)]

def square_layout (fs : List (Site → R)) (E H U : R) : Prop :=
    sq fs A B = E ∧ sq fs B C = E ∧ sq fs C D = E ∧ sq fs D A = E ∧
    sq fs A C = H ∧ sq fs B D = H ∧
    sq fs A O = U ∧ sq fs B O = U ∧ sq fs C O = U ∧ sq fs D O = U

theorem lifted_layout (a z : R) :
    square_layout (lifted a z) (2*a^2+4*z^2) (4*a^2) (a^2+z^2) := by
  simp [square_layout, lifted, sq, chart, A,B,C,D,O]
  grind

theorem delay_non_euclidean (t s n : Nat) (hn : 0 < n) (hp : 0 < t+s)
    (fs : List (Site → R)) : ¬ realizes fs (delay (family t s) n) := by
  rw [delay_family]
  intro h
  obtain ⟨hs,ht⟩ := irrational_ratio (n*s) (n*t) (calibration _ _ fs h)
  have hpos := Nat.mul_pos hn hp
  rw [Nat.left_distrib, ht, hs] at hpos
  contradiction
end

end Obstruction

