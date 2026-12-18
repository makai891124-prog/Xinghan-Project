import JointCost

/-! Transpose the data table: a row now records one oriented cut,
and a column is a site. Integer weights are represented by repetitions.
Equal length and complement symmetry can always be achieved by padding
constant rows and adding reversed copies. -/
namespace Hierarchy
open JointCost
variable {X : Type}
def neg (q : Test X) : Test X := fun x => !(q x)

def price (t : List (Test X)) (xs : List X) : Int :=
  if t.isEmpty then 0 else (xs.length : Int) - hit t xs - hit (t.map neg) xs

theorem invert {qs : List (Test X)} {xs ys : List X} (h : Minimal qs xs ys) :
    gap (qs.map neg) xs ys =
      if qs.length % 2 = 0 then gap qs xs ys else -gap qs xs ys := by
  induction qs generalizing xs ys with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨_,hn,e⟩ := branch h
    rw [List.map_cons, ←yes_gap]
    change gap (qs.map neg) (xs.filter fun x => !(q x)) (ys.filter fun x => !(q x)) = _
    rw [ih hn, e, List.length_cons]
    split <;> split <;> omega

theorem zero_neg {t : List (Test X)} {xs ys : List X}
    (h : (rows t xs).Perm (rows t ys)) : gap (t.map neg) xs ys = 0 := by
  apply perm_implies_gap (qs:=t.map neg) _ _ (.refl _)
  have g := h.map (List.map Bool.not)
  unfold rows answer at *
  simpa [List.map_map, Function.comp_def,neg] using g

theorem proper {t qs : List (Test X)} {xs ys : List X} (h : Minimal qs xs ys)
    (s : t.Sublist qs) (lt : t.length < qs.length) : price t xs = price t ys := by
  have he := ((minimal_iff _ _ _).mp h).2 t s lt
  have len := he.length_eq
  simp [rows] at len
  have a := h.below t s lt
  have b := zero_neg he
  unfold gap at a b
  unfold price
  split <;> omega

/-- Under complement symmetry and equal total weight, the first price
discrepancy is a minimal joint contrast of even order. -/
theorem first_even {qs : List (Test X)} {xs ys : List X}
    (len : xs.length = ys.length)
    (sym : ∀ t : List (Test X), t.Sublist qs → gap (t.map neg) xs ys = gap t xs ys)
    (ne : price qs xs ≠ price qs ys)
    (below : ∀ t : List (Test X), t.Sublist qs → t.length < qs.length →
             price t xs = price t ys) :
    Minimal qs xs ys ∧ qs.length % 2 = 0 := by
  have aux (t : List (Test X)) (s : t.Sublist qs) :
      price t xs = price t ys ↔ gap t xs ys = 0 := by
    cases t with
    | nil => simp [price,gap,nil_hit,len]
    | cons q ts =>
      have e := sym _ s
      simp only [price,List.isEmpty_cons,Bool.false_eq_true,ite_false,gap] at *
      omega
  have h : Minimal qs xs ys :=
    ⟨fun g => ne ((aux _ (.refl _)).mpr g), fun t s lt => (aux _ s).mp (below t s lt)⟩
  have g := invert h
  rw [sym _ (.refl _)] at g
  have d := h.diff
  refine ⟨h,?_⟩
  split at g <;> omega

/-- Quantitative cutoff for padded, doubled systems with N units per
side before doubling. Keep the amplitude of the price difference. -/
theorem price_volume {qs : List (Test X)} {xs ys : List X} {N : Nat}
    (lx : xs.length = 2*N) (ly : ys.length = 2*N)
    (sym : ∀ t : List (Test X), t.Sublist qs → gap (t.map neg) xs ys = gap t xs ys)
    (ne : price qs xs ≠ price qs ys)
    (below : ∀ t : List (Test X), t.Sublist qs → t.length < qs.length →
             price t xs = price t ys) :
    2^qs.length * (price qs xs - price qs ys).natAbs ≤ 8*N := by
  have h := (first_even (lx.trans ly.symm) sym ne below).1
  have v := volume h
  have e := sym qs (.refl _)
  have amp : (price qs xs - price qs ys).natAbs = 2 * (gap qs xs ys).natAbs := by
    unfold price at *
    unfold gap at e ⊢
    by_cases z : qs.isEmpty = true
    · simp [z] at ne
    · rw [ite_eq_right z, ite_eq_right z]

      omega
  rw [amp,←Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc]
  omega
open Parity
/-- All even sizes have ambiguity. Both orientations are counted. -/
theorem even_example (n : Nat) :
    let k := 2*n+2
    let l := side k false
    let r := side k true
    (∀ t : List (Test Bits), t.Sublist (coords k) → t.length < k → price t l = price t r) ∧
    price (coords k) l ≠ price (coords k) r := by
  intro k l r
  have h : Minimal (coords k) l r := sharp k
  refine ⟨fun t s lt => proper h s (by rw [length_coords]; exact lt),?_⟩
  have le : l.length = r.length := (length_side (2*n+1) false).trans
    (length_side (2*n+1) true).symm
  have e := invert h
  rw [length_coords,ite_eq_left (by unfold k; omega)] at e
  have d := h.diff
  have z : (coords k).isEmpty = false := rfl
  simp only [price,z,Bool.false_eq_true,ite_false,gap] at *
  omega

end Hierarchy





