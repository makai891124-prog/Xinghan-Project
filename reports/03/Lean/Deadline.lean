import Visibility

/-! Width and time are separate resources. Release coordinates 0 through d-2
    at their indices, and coordinate d-1 at T. For T ≥ d-1 at most one
    coordinate arrives per tick. Idle ticks do not add a test to the menu. -/
namespace Deadline
open Visibility JointCost Parity

abbrev width (n : Nat) := 2*n+2

/-- The parity witnesses have exactly one distinguishing sublist. -/
theorem sublist_scalar (n k : Nat) (xs : List (Test Bits))
    (sub : xs.Sublist (coords (2*n+2))) :
    Scalar xs (transpose (side (width n) false)) (transpose (side (width n) true)) k ↔
      xs.length < (width n) ∨ k < (width n) := by
  obtain ⟨low,ne⟩ := Hierarchy.even_example n
  constructor
  · intro p
    by_cases short : xs.length < (width n)
    · exact .inl short
    right
    apply Nat.lt_of_not_ge
    intro hk
    have full : xs = coords (width n) :=
      sub.eq_of_length_le (by rw [length_coords]; unfold width at *; omega)
    obtain ⟨h,eq⟩ := realize (coords (width n)) (by rw [length_coords]; unfold width; omega)
    have u := p h (by rw [eq,full]; exact .refl _) (by rw [eq,length_coords]; exact hk)
    apply ne
    change Hierarchy.price (coords (width n)) (side (width n) false) = Hierarchy.price (coords (width n)) (side (width n) true)
    rw [←eq, ←transpose_price, ←transpose_price, u]
  · intro p h sh lim
    have hl := sh.length_le
    have u := low (items h) (sh.trans sub) (by unfold width at *; omega)
    rw [←transpose_price, ←transpose_price] at u
    exact Int.ofNat_inj.mp u

theorem sublist_paired (n r : Nat) (xs : List (Test Bits))
    (sub : xs.Sublist (coords (2*n+2))) :
    Paired xs (transpose (side (width n) false)) (transpose (side (width n) true)) r ↔
      xs.length < (width n) ∨ r ≤ n := by
  rw [paired_iff, sublist_scalar n (2*r) xs sub]
  unfold width
  omega

def menu (d T t : Nat) : List (Test Bits) :=
  if t < T then (coords d).take (min (t+1) (d-1)) else coords d

theorem menu_sublist (d T t : Nat) : (menu d T t).Sublist (coords d) := by
  unfold menu
  split
  · exact List.take_sublist _ _
  · exact .refl _

theorem menu_length (d T t : Nat) : (menu d T t).length =
    if t < T then min (t+1) (d-1) else d := by
  unfold menu
  split
  · rw [List.length_take, length_coords]; omega
  · rw [length_coords]

theorem releases (d T t : Nat) (hT : d-1 ≤ T) :
    (menu d T t).length ≤ (menu d T (t+1)).length ∧
    (menu d T (t+1)).length ≤ (menu d T t).length + 1 := by
  rw [menu_length, menu_length]
  split <;> split <;> omega

theorem scalar_time (n T t k : Nat) :
    Scalar (menu (width n) T t) (transpose (side (width n) false)) (transpose (side (width n) true)) k ↔
      t < T ∨ k < (width n) := by
  rw [sublist_scalar n k _ (menu_sublist (width n) T t), menu_length]
  unfold width
  split <;> omega

theorem paired_time (n T t r : Nat) :
    Paired (menu (width n) T t) (transpose (side (width n) false)) (transpose (side (width n) true)) r ↔
      t < T ∨ r ≤ n := by
  rw [paired_iff, scalar_time n T t (2*r)]
  unfold width
  omega

/- A clock window of w ticks keeps arrivals with t+1-w ≤ arrival ≤ t.
   If T+w ≤ t the last arrival has expired as well. The two branches
   separately handle expiration of the final coordinate and of the prefix. -/
def retained (d T w t : Nat) : List (Test Bits) :=
  if T+w ≤ t then [] else (menu d T t).drop (min (t+1-w) (d-1))

theorem retained_sublist (d T w t : Nat) :
    (retained d T w t).Sublist (coords d) := by
  unfold retained
  split
  · simp
  · exact (List.drop_sublist _ _).trans (menu_sublist d T t)

theorem retained_short (d T w t : Nat) (hd : 2 ≤ d) :
    (retained d T w t).length < d ↔ t < T ∨ w ≤ t := by
  unfold retained
  split
  · simp only [List.length_nil]; omega
  · rw [List.length_drop, menu_length]
    split <;> omega

theorem scalar_window (n T w t k : Nat) :
    Scalar (retained (width n) T w t) (transpose (side (width n) false)) (transpose (side (width n) true)) k ↔
      t < T ∨ w ≤ t ∨ k < (width n) := by
  rw [sublist_scalar n k _ (retained_sublist (width n) T w t),
    retained_short (width n) T w t (by unfold width; omega), or_assoc]

theorem paired_window (n T w t r : Nat) :
    Paired (retained (width n) T w t) (transpose (side (width n) false)) (transpose (side (width n) true)) r ↔
      t < T ∨ w ≤ t ∨ r ≤ n := by
  rw [paired_iff, scalar_window n T w t (2*r)]
  unfold width
  omega

theorem window_feasible (n T w r : Nat) :
    (∃ t, ¬ Paired (retained (width n) T w t) (transpose (side (width n) false))
      (transpose (side (width n) true)) r) ↔ T < w ∧ n < r := by
  constructor
  · rintro ⟨t,ne⟩
    rw [paired_window n T w t r] at ne
    omega
  · intro p
    refine ⟨T, ?_⟩
    rw [paired_window n T w T r]
    omega

end Deadline

