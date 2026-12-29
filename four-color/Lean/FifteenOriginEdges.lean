import FifteenOriginTri

/-!
同一次观察的两端若可分别重选原点而不记录转换，就能在任意底图上伪造任意位序列。完全五点图立即区分这个较弱的条件与真实标定。
-/
namespace Xinghan.Marked.Moving

open Exchange Compass DASMobius

variable {S : Type} {A : S → S → Prop} {i j : S}
variable {n : Nat} {w v : S → S → Bool} {b : Bool} {p : Fin n → S}

def separate (a b : MovingFrame) (x y : Q) := decide (a.read x ≠ b.read y)

theorem freely (x y : Q) (t : Bool) :
    ∃ a b : Q, separate (shift a .z) (shift b .z) x y = t := by
  have h : Q.exp .z = 1 := rfl
  cases t with
  | false =>
    refine ⟨x,y,?_⟩
    simp [separate,shift]
  | true =>
    refine ⟨x,y+1,?_⟩
    have p : y+(y+1)=1 := by rw [← assocQ,doubleQ,zero_add]
    simp [separate,shift,p,h,Ne.symm one_nz]

theorem local_copies (c : S → Q) (h : 0 < n) (p : Fin n → S) (t : Fin n → Bool) :
    ∃ l r : Fin n → Q, ∀ i,
    separate (shift (l i) .z) (shift (r i) .z)
      (c (p i)) (c (p (Compass.step h i))) = t i := by
  let b (i : Fin n) := c (p (Compass.step h i))
  have q := fun i => freely (c (p i)) (b i) (t i)
  let l := fun i => Classical.choose (q i)
  have v := fun i => Classical.choose_spec (q i)
  exact ⟨l,fun i => Classical.choose (v i),fun i => Classical.choose_spec (v i)⟩

def completeFive (a b : Fin 5) := a ≠ b

theorem no_five : ¬ Four completeFive := by
  rw [← colors]
  rintro ⟨c,h⟩
  have d : Kempe.Distinct c 0 1 2 3 := by
    exact ⟨h _ _ (by unfold completeFive; decide),h _ _ (by unfold completeFive; decide),h _ _ (by unfold completeFive; decide),
      h _ _ (by unfold completeFive; decide),h _ _ (by unfold completeFive; decide),h _ _ (by unfold completeFive; decide)⟩
  rcases d.covers (c 4) with t|t|t|t <;> exact h 4 _ (by unfold completeFive; decide) t

theorem no_grid : ¬ ∃ x y : Fin 5 → Int, ParityArea completeFive x y := by
  rw [← four_iff_area (A := completeFive) (fun _ _ e => e) (fun _ _ e => Ne.symm e)]
  exact no_five

end Xinghan.Marked.Moving
