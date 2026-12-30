import RimProbeGrid

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


def six {α : Type} (a b c d e f : α) : Fin 6 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f

theorem six_ext {α : Type} {s t : Fin 6 → α}
    (a : s 0 = t 0) (b : s 1 = t 1) (c : s 2 = t 2)
    (d : s 3 = t 3) (e : s 4 = t 4) (f : s 5 = t 5) : s = t := by
  funext i
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d
  | 4 => exact e
  | 5 => exact f

abbrev Six := Fin 6 → Hue

def nearSix (t : Six) : Prop :=
  t 0 ≠ t 1 ∧ t 1 ≠ t 2 ∧ t 2 ≠ t 3 ∧ t 3 ≠ t 4 ∧ t 4 ≠ t 5 ∧ t 5 ≠ t 0

def gap (t : Six) (x y : Hue) : Prop :=
  x ≠ y ∧ x ≠ t 5 ∧ x ≠ t 0 ∧ x ≠ t 1 ∧ x ≠ t 2 ∧
  y ≠ t 2 ∧ y ≠ t 3 ∧ y ≠ t 4 ∧ y ≠ t 5

structure Patch (E : Finset (V × V)) (u : Fin 6 → V) (T : Tables V) : Prop where
  disk : diskOrderOn E u
  flex : Flexible E T
  around : ∀ f ∈ T, nearSix (f ∘ u)
  rename : ∀ σ : Hue ≃ Hue, ∀ f ∈ T, σ ∘ f ∈ T
  shut : ∀ f ∈ T, ∀ x y, ¬gap (f ∘ u) x y

lemma Patch.rename_eq (h : Patch E u T) (σ : Hue ≃ Hue) (t : Six) :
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

lemma Patch.blank (h : Patch E u T) {t : Six} (x y : Hue) (g : gap t x y) :
    weightAt u T t = 0 := by
  rw [weight_sum]
  apply Finset.sum_eq_zero
  intro f v
  exact ite_eq_right (fun q : f ∘ u = t => h.shut f v x y (q.symm ▸ g))

end Frontier

end Xinghan.Plane
