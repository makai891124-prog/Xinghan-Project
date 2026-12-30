import SpinValue

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {a b : Bool} {J : I → Prop} {w : I → Hue}

variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T U : Tables V} {f : V → Hue} {p : V → Bool} {t : List I}

def Flexible (E : Finset (V × V)) (T : Tables V) :=
  ∀ b, ∀ f ∈ T, ∀ L : V → Prop, whole (sameChain E (lane b ∘ f)) L → untilAt b L f ∈ T

def subtable (b : Bool) (T : Tables V) (p : V → Bool) :=
  T.filter (fun f => lane b ∘ f = p)

def live (I : Type) (_ : I) : Prop := True

lemma by_lane (z : diskOrderOn E u) (m : Flexible E T) (b : Bool) (p : V → Bool) :
    Batch b (sameChain E p) u (live I) (subtable b T p) := by
  refine ⟨symmetric_parts (fun _ _ h => h.symm),
    z _ (Finset.filter_subset _ _),fun _ _ _ _ => trivial,?_,?_⟩
  · intro f k i j e
    have h := (Finset.mem_filter.mp k).2
    have s := chain_value e
    rw [←h] at s
    exact s
  · intro L w _ f k
    obtain ⟨t,d⟩ := Finset.mem_filter.mp k
    refine Finset.mem_filter.mpr ⟨m b f t L (by rw [d];exact w),?_⟩
    funext v
    rw [←d,comp_apply,comp_apply,untilAt]
    split <;> simp [lane_invert]

variable [Fintype V] [Fintype I]

theorem commutes (z : diskOrderOn E u) (m : Flexible E T) (b : Bool) :
    axis b * matrixSum T u (live I) = matrixSum T u (live I) * axis b := by
  have s : (∑ p, matrixSum (subtable b T p) u (live I)) = matrixSum T u (live I) := by
    unfold matrixSum subtable
    refine Eq.trans ?_ (Finset.sum_fiberwise T (fun f => lane b ∘ f)
      (fun f => productAt (live I) (f ∘ u)))
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext
    simp
  rw [←s,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun p _ => slide_sum (by_lane z m b p))

def weight (w : I → Hue) := productAt (live I) w (unitAt 0) 0

theorem sum_weight (z : diskOrderOn E u) (m : Flexible E T) :
    (∑ f ∈ T, weight (f ∘ u)) = (T.card : ℚ) := by
  have h : matrixSum T u (live I) (unitAt 0) 0 = (T.card : ℚ) :=
    (at_zero (commutes z m false) (commutes z m true)).trans (base_value _ _ _)
  rwa [matrixSum,sum_eval] at h

end Spin

end Xinghan.Plane
