import RimProbeForkTest

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

open Spin Canopy
variable {p : Fin 5 → V} {s r m : Fin 5} {Q : V → V → Prop}
variable {f g : V → Hue}

variable {a₀ b₀ : Fin 5 → Hue} {D : Fin 5 → Prop} {T : Tables V}
variable {p₁ p₂ : Fin 5 → V}

lemma shift_code (f : V → Hue) (p : Fin 5 → V) (s : Fin 5) :
    f ∘ ringShift p s = ringShift (f ∘ p) s := rfl

lemma two_shifts {V : Type} (p : Fin 5 → V) (r s : Fin 5) :
    ringShift (ringShift p r) s = ringShift p (r+s) := by
  funext i
  simp only [ringShift,add_assoc]

lemma shift_one_to_one {V : Type} (s : Fin 5) :
    Injective (fun p : Fin 5 → V => ringShift p s) := by
  intro a b h
  funext i
  have r := congrFun h (i-s)
  simpa only [ringShift,add_comm s,sub_add_cancel] using r

variable [Fintype V]

def readCount (L : V → V → Prop) (p : Fin 5 → V) (w : Fin 5 → Hue) :=
  weightAt p (validRows (allEdges L)) w

lemma read_shift (L : V → V → Prop) (p : Fin 5 → V) (s : Fin 5) (w : Fin 5 → Hue) :
    readCount L (ringShift p s) (ringShift w s) = readCount L p w := by
  unfold readCount
  rw [weight_sum,weight_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [shift_code, (shift_one_to_one s).eq_iff]

lemma read_relabel (L : V → V → Prop) (p : Fin 5 → V) (w : Fin 5 → Hue) (σ : Hue ≃ Hue) :
    readCount L p w = readCount L p (σ ∘ w) := by
  have rename (τ : Hue ≃ Hue) : ∀ f ∈ validRows (allEdges L), τ ∘ f ∈ validRows (allEdges L) :=
    fun _ v => rim_rows.mpr (fun _ _ e => τ.injective.ne ((rim_rows.mp v) e))
  unfold readCount
  rw [weight_sum,weight_sum]
  apply Finset.sum_nbij' (fun f => σ ∘ f) (fun f => σ.symm ∘ f)
    (rename σ) (rename σ.symm)
  · intro f _
    funext i
    exact σ.symm_apply_apply (f i)
  · intro f _
    funext i
    exact σ.apply_symm_apply (f i)
  intro f _
  have a : (σ ∘ f) ∘ p = σ ∘ w ↔ f ∘ p = w :=
    ⟨fun e => funext fun i => σ.injective (congrFun e i),fun e => congrArg (σ ∘ ·) e⟩
  split <;> split <;> first | rfl | tauto

end Frontier

end Xinghan.Plane
