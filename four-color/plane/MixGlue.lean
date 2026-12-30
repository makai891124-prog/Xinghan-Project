import MixMarginals

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}

variable {L : Network D V}
variable [Fintype D]


def glue (L : Network D V) (S : Set V) (u v : D → ℚ) (x : D) :=
  if L.src x ∈ S then u x else v x

lemma load_here (w u : D → ℚ) (e : ∀ x, L.src x = i → w x = u x) :
    mass L w i = mass L u i := by
  apply Finset.sum_congr rfl
  intro x _
  split
  next h => exact e x h
  rfl

lemma glued_integral (r : Integral (shrink L S) u) (t : Integral (shrink L Sᶜ) v)
    (same : ∀ x, L.out S x → u x = v x) : Integral L (glue L S u v) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x
    unfold glue
    split
    · exact r.nn x
    exact t.nn x
  · intro x
    have a : u (L.rev x) = u x := r.symm x
    have b : v (L.rev x) = v x := t.symm x
    rw [glue,glue,a,b]
    change (if L.dst x ∈ S then u x else v x) = _
    by_cases i : L.src x ∈ S
    · rw [ite_eq_left i]
      split
      · rfl
      next j => exact (same x ⟨i,j⟩).symm
    rw [ite_eq_right i]
    split
    next j =>
      have f := same (L.rev x) ⟨j,by rw [L.back];exact i⟩
      rw [a,b] at f
      exact f
    rfl
  · intro x g
    rw [glue]
    split
    · exact r.loop x (congrArg (project S) g)
    exact t.loop x (congrArg (project Sᶜ) g)
  · intro i
    by_cases e : i ∈ S
    · rw [load_here (L:=L) (i:=i) (glue L S u v) u (fun x d => by simp [glue,d,e]),←inside_mass _ _ e]
      exact r.vertex _
    rw [load_here (L:=L) (i:=i) (glue L S u v) v (fun x d => by simp [glue,d,e]),
      ←inside_mass _ _ (show i ∈ Sᶜ from e)]
    exact t.vertex _
  intro x
  unfold glue
  split
  · exact r.binary x
  exact t.binary x

end Marginal

end Xinghan.Plane
