import TreePalette

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

variable {L M N A B C : Shape} {I J K H : Prop}

variable {X Y Z P Q n i j a₁ a₂ : ℕ} {S W : List ℕ}
variable {E F : List (ℕ × ℕ)} {e f : ℕ × ℕ} {D : ℕ → Bool}

variable {d h : Fin n → Bool} {k : ℕ → Bool} {i₁ j₁ : Bool}

variable {p' q' x' y' : Hue}

lemma ribbon_all (a : s.length = n) : ∃ d h : Fin n → Bool, ribbon d h = s := by
  subst n
  exact ⟨fun i => (s.get i).1,fun i => (s.get i).2,List.ofFn_get s⟩

lemma positive_iff {β : Type} [Fintype β] (f : β → ℕ) :
    0 < ∑ i, f i ↔ ∃ i, 0 < f i := by
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp

lemma under_total (T U : Shape) (n : ℕ) (i j : Bool) :
    0 < totals T U n i j ↔ ∃ d h : Fin n → Bool, twin T U d h i j := by
  simp only [totals,census,positive_iff]
  apply exists_congr
  intro d
  apply exists_congr
  intro h
  split <;> simp_all

theorem totals_iff (g : deg T = n) (i j : Bool) :
    0 < totals T U n i j ↔ meet T U (true,false) (false,false) (false,i) (true,j) := by
  rw [under_total]
  constructor
  · rintro ⟨d,h,a,b⟩
    exact ⟨_,a,b⟩
  rintro ⟨s,t,u⟩
  obtain ⟨d,h,rfl⟩ := ribbon_all ((strip_len t).trans g)
  exact ⟨d,h,t,u⟩

def apart (p q x y : Hue) := p ≠ q ∧ x ≠ y ∧ x ≠ p ∧ y ≠ q

lemma apart_rev (k : apart p q x y) : apart x y p q := ⟨k.2.1,k.1,k.2.2.1.symm,k.2.2.2.symm⟩

def bar (x y : Hue) : Bool := decide (x ≠ y)

lemma bar_zero : bar x y = false ↔ x = y := by simp [bar]
lemma bar_one : bar x y = true ↔ x ≠ y := by simp [bar]
lemma bar_symm (x y : Hue) : bar x y = bar y x := by simp [bar,ne_comm]

lemma same_apart (k : apart p q x y) :
    same p q x y (true,false) (false,false) (false,bar x q) (true,bar y p) := by
  obtain ⟨a,b,c,d⟩ := k
  simp [same,a,b,c.symm,d.symm,eq_comm (a:=false) (b:=bar x q),
    eq_comm (a:=false) (b:=bar y p),bar_zero,eq_comm (a:=p) (b:=y),eq_comm (a:=q) (b:=x)]

theorem tabulate (g : deg T = n) (r : apart p q x y) :
    meet T U p q x y ↔ 0 < totals T U n (bar x q) (bar y p) :=
  (meet_same (same_apart r)).trans (totals_iff g _ _).symm

end Canopy

end Xinghan.Plane
