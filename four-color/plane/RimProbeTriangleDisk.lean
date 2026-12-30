import RimProbePrefixLaw

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {u : Fin 7 → V} {T : Tables V} {E : Finset (V × V)}

def seven {α : Type} (a b c d e f g : α) : Fin 7 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g

theorem seven_ext {α : Type} {s t : Fin 7 → α}
    (a : s 0 = t 0) (b : s 1 = t 1) (c : s 2 = t 2)
    (d : s 3 = t 3) (e : s 4 = t 4) (f : s 5 = t 5) (g : s 6 = t 6) : s = t := by
  funext i
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d
  | 4 => exact e
  | 5 => exact f
  | 6 => exact g

abbrev Seven := Fin 7 → Hue

/-- Three interior vertices in a triangle, with degrees 5,5,6. -/
def triangleRoom (t : Seven) (a b c : Hue) : Prop :=
  a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
  a ≠ t 0 ∧ a ≠ t 1 ∧ a ≠ t 2 ∧
  b ≠ t 2 ∧ b ≠ t 3 ∧ b ≠ t 4 ∧
  c ≠ t 4 ∧ c ≠ t 5 ∧ c ≠ t 6 ∧ c ≠ t 0

structure TriangleDisk (E : Finset (V × V)) (u : Fin 7 → V) (T : Tables V) : Prop where
  disk : diskOrderOn E u
  flex : Flexible E T
  rename : ∀ σ : Hue ≃ Hue, ∀ f ∈ T, σ ∘ f ∈ T
  shut : ∀ f ∈ T, ∀ a b c, ¬triangleRoom (f ∘ u) a b c

lemma TriangleDisk.vacant (h : TriangleDisk E u T) {t : Seven} (a b c : Hue)
    (r : triangleRoom t a b c) : weightAt u T t = 0 := by
  rw [weight_sum]
  apply Finset.sum_eq_zero
  intro f v
  exact ite_eq_right (fun q : f ∘ u = t => h.shut f v _ _ _ (q.symm ▸ r))

lemma TriangleDisk.rename_eq (h : TriangleDisk E u T) (σ : Hue ≃ Hue) (t : Seven) :
    weightAt u T t = weightAt u T (σ ∘ t) := by
  rw [weight_sum,weight_sum]
  apply Finset.sum_nbij' (fun f => σ ∘ f) (fun f => σ.symm ∘ f)
    (h.rename σ) (h.rename σ.symm)
  · intro f _
    funext i
    exact σ.symm_apply_apply (f i)
  · intro f _
    funext i
    exact σ.apply_symm_apply (f i)
  intro f _
  have a : (σ ∘ f) ∘ u = σ ∘ t ↔ f ∘ u = t := by
    constructor
    · intro e
      exact funext (fun i => σ.injective (congrFun e i))
    · exact fun e => congrArg (σ ∘ ·) e
  split <;> split <;> first | rfl | tauto


lemma TriangleDisk.relabel (h : TriangleDisk E u T) {t s : Seven} (σ : Hue ≃ Hue)
    (e : σ ∘ t = s) : weightAt u T t = weightAt u T s :=
  (h.rename_eq σ t).trans (congrArg _ e)

end Frontier

end Xinghan.Plane
