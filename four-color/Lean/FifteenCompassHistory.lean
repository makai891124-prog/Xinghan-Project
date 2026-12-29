import FifteenCompassTranslate

/-!
每对整数坐标给出一张平面。有向面积先跨平面相加，再取二倍面积的奇偶，就得到回返积。
-/
namespace Xinghan.Marked.Compass

open Exchange DASMobius DASFoundations

variable {S : Type} {s : List S} {r a b c i j : S} {n : Nat}
variable {w v g : S → S → Bool} {f d : S → Bool}
variable {l : List (Layer S)}

def pathArea (h : 0 < n) (p : Fin n → S) (l : List (Layer S)) :=
  plusInt n (fun i => signedSum l (cyclic h p i) (cyclic h p (i+1)))

theorem read_history (h : 0 < n) (p : Fin n → S) (l : List (Layer S)) :
    holonomy (circuit h p (sum l)) = spin (low (pathArea h p l)) := by
  rw [holonomy,pathArea,← product_int]
  apply signProd_congr
  intro i m
  rw [dite_eq_left m,circuit,read_sum]
  have z : (⟨i%n,Nat.mod_lt i h⟩ : Fin n) = ⟨i,m⟩ := Fin.ext (Nat.mod_eq_of_lt m)
  rw [cyclic,z]; rfl

abbrev Grid (S : Type) := (S → Int) × (S → Int)

def intLayers (g : List (Grid S)) : List (Layer S) :=
  g.map fun m => (fun i => low (m.1 i),fun i => low (m.2 i))

def totalArea (h : 0 < n) (p : Fin n → S) : List (Grid S) → Int
  | [] => 0
  | (x,y)::g => twiceArea h p x y + totalArea h p g

theorem hol_add (h : 0 < n) (p : Fin n → S) (w v : S → S → Bool) :
    holonomy (circuit h p (delta w v)) =
      holonomy (circuit h p w) * holonomy (circuit h p v) := by
  rw [holonomy,holonomy,holonomy,← signProd_mul]
  apply signProd_congr
  intro i m
  simp only [dite_eq_left m,circuit,signed_diff]

theorem int_history (h : 0 < n) (p : Fin n → S) (g : List (Grid S)) :
    holonomy (circuit h p (sum (intLayers g))) = spin (low (totalArea h p g)) := by
  induction g with
  | nil =>
    rw [read_history]
    have zeroPlus : ∀ k, plusInt k (fun _ => 0) = 0 := by
      intro k; induction k <;> simp_all [plusInt]
    simp [pathArea,signedSum,intLayers,zeroPlus,totalArea]
  | cons m g ih =>
    obtain ⟨x,y⟩ := m
    change holonomy (circuit h p (delta (projectPair x y) (sum (intLayers g)))) = _
    rw [totalArea,hol_add,shoelace,ih,low_add,spin_xor]

def expand (l : List (Layer S)) : List (Grid S) :=
  l.map fun m => (fun i => (encode (m.1 i)).toNat,fun i => (encode (m.2 i)).toNat)

theorem expand_ok (l : List (Layer S)) : intLayers (expand l) = l := by
  simp [intLayers,expand,Function.comp_def,extract]

end Xinghan.Marked.Compass
