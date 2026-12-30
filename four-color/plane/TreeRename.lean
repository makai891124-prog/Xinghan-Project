import TreeCapping

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

variable {R H Z : Shape} {F Gs Fs Ks : List Shape}
variable {u v y₁ y₂ p q e f g : List Digit} {d : Digit}


structure Rename (σ : Digit → Digit) : Prop where
  inj : Injective σ
  gate : ∀ x y, σ (-x-y) = -σ x - σ y

lemma plus_rename (a : Digit) : Rename (· + a) := by
  refine ⟨fun _ _ h => add_right_cancel h,?_⟩
  intro x y
  calc
    _ = -x-y+a-(a+a+a) := by rw [thrice,sub_zero]
    _ = _ := by abel

lemma flip_rename (a : Digit) : Rename (fun t => -t + a) := by
  refine ⟨fun _ _ h => neg_injective (add_right_cancel h),?_⟩
  intro x y
  calc
    _ = -(-x-y)+a-(a+a+a) := by rw [thrice,sub_zero]
    _ = _ := by abel

lemma rename_two (i : a ≠ b) (j : c ≠ d) :
    ∃ σ : Digit → Digit, Rename σ ∧ σ a = c ∧ σ b = d := by
  have h : ∀ x y : Digit, x ≠ 0 → y ≠ 0 → x = y ∨ -x = y := by decide
  rcases h _ _ (sub_ne_zero.mpr i.symm) (sub_ne_zero.mpr j.symm) with h|h
  · refine ⟨_,plus_rename (c-a),by abel,?_⟩
    calc
      _ = b-a+c := by abel
      _ = _ := by rw [h]; abel
  refine ⟨_,flip_rename (c+a),by abel,?_⟩
  calc
    _ = -(b-a)+c := by abel
    _ = _ := by rw [h]; abel

variable {σ : Digit → Digit}

lemma rename_run (s : Rename σ) (r : Run T u a) : Run T (u.map σ) (σ a) := by
  induction r with
  | tip => exact .tip _
  | join _ _ n g h =>
    rw [List.map_append,s.gate]
    exact .join g h (s.inj.ne n)

lemma rename_forest (s : Rename σ) (r : ForestRun F u x) :
    ForestRun F (u.map σ) (x.map σ) := by
  induction r with
  | nil => exact .nil
  | head t _ h =>
    rw [List.map_append]
    exact .head (rename_run s t) h

def SymmetricPorts (J : List Digit → Digit → Prop) :=
  ∀ {σ : Digit → Digit} {u : List Digit} {a : Digit}, Rename σ → J u a → J (u.map σ) (σ a)

theorem inside_sym (A : Shape) (F : List Shape) : SymmetricPorts (InsideOpen A F) := by
  rintro σ u a s ⟨w,r,k⟩
  exact ⟨_,rename_run s r,rename_forest s k⟩

theorem outside_sym (P : Socket) (R : Shape) : SymmetricPorts (OutsideOpen P R) := by
  rintro σ u a s ⟨p,q,b,l,r,k⟩
  refine ⟨p.map σ,q.map σ,σ b,(List.length_map σ).trans l,?_,?_⟩
  · simpa only [List.map_append,List.map_cons,List.map_nil] using rename_run s r
  simpa only [List.map_append] using rename_run s k

end Canopy

end Xinghan.Plane
