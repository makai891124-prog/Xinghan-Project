import TreeTable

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

lemma add_ends (T : Shape) :
    deg (beginWith leaf T) = deg T + 1 ∧ deg (endWith leaf T) = deg T + 1 := by
  induction T with
  | leaf => exact ⟨rfl,rfl⟩
  | fork l r il ir =>
    simp only [beginWith,endWith,deg,il.1,ir.2]
    omega

lemma cast_off_left (k : Strip (beginWith leaf T) x s y) :
    ∃ z v, s = z :: v ∧ x ≠ z ∧ Strip T x v y := by
  induction T generalizing s y with
  | leaf =>
    cases k with
    | split h g d =>
      cases h
      cases g
      exact ⟨_,[],rfl,by assumption,.base d⟩
  | fork l r il ir =>
    cases k with
    | split h g d =>
      obtain ⟨z,v,rfl,a,b⟩ := il h
      exact ⟨z,_,rfl,a,.split b g d⟩

lemma cast_off_right (k : Strip (endWith leaf T) x s y) :
    ∃ v z, s = v ++ [z] ∧ z ≠ y ∧ Strip T x v y := by
  induction T generalizing x s with
  | leaf =>
    cases k with
    | split h g d =>
      cases h
      cases g
      exact ⟨[],_,rfl,by assumption,.base d⟩
  | fork l r il ir =>
    cases k with
    | split h g d =>
      obtain ⟨v,z,rfl,a,b⟩ := ir g
      exact ⟨_,z,by rw [List.append_assoc,List.cons_append],a,.split h b d⟩

/-- Move the initial point of one boundary past the new corner.
    Keep a suffix B until the former left endpoint comes last. -/
def around : Shape → Shape → Shape
  | leaf, B => fork leaf B
  | fork l r, B => around l (fork r B)

lemma around_deg (T B : Shape) : deg (around T B) = deg T + 1 + deg B := by
  induction T generalizing B with
  | leaf => rfl
  | fork l r il ir => rw [around,il,deg,deg]; omega

theorem around_strip (k : Strip (around T B) p w x) :
    ∃ s y t, w = s ++ y :: t ∧ Strip T x s y ∧ Strip B y t x := by
  induction T generalizing B w with
  | leaf =>
    cases k with
    | split a b d =>
      cases a
      exact ⟨[],_,_,rfl,.base (strip_ne b).symm,b⟩
  | fork l r il ir =>
    obtain ⟨s,z,t,rfl,a,b⟩ := il k
    cases b with
    | split h g d =>
      exact ⟨_,_,_,by rw [List.append_assoc,List.cons_append],.split a h (strip_ne g).symm,g⟩

lemma last_entry {s t : List Hue} (k : s ++ [x] = t ++ [y]) : s = t ∧ x = y := by
  have d := congrArg List.length k
  simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at d
  obtain ⟨a,b⟩ := List.append_inj k d
  exact ⟨a,(List.singleton_inj.mp b)⟩

end Canopy

end Xinghan.Plane
