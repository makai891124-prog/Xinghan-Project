import RimProbeSpotNames

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

def twoTags (T : Tables V) (a b c d : V) :=
  (T.filter (fun f => f c = f d)).filter (fun f => f a = f b)

theorem SealedDisk.identified (h : SealedDisk E p T) (a b : V) :
    ((twoTags T (p 1) (p 3) a b).card : ℤ) =
      24 * ∑ f ∈ holdRim T p lockB, if f a = f b then (1:ℤ) else 0 := by
  have n : ∀ σ : Hue ≃ Hue, ∀ f ∈ T.filter (fun g => g a = g b),
      σ ∘ f ∈ T.filter (fun g => g a = g b) := by
    intro σ f t
    obtain ⟨m,k⟩ := Finset.mem_filter.mp t
    exact Finset.mem_filter.mpr ⟨h.rename σ f m,congrArg σ k⟩
  have e := five_scale n (p:=p) (fun f m => h.full f (Finset.mem_filter.mp m).1)
  rw [twoTags,e,Finset.sum_boole]
  unfold weightAt
  apply congrArg (fun W : Tables V => 24 * (W.card:ℤ))
  ext f
  simp [holdRim,and_comm,and_assoc]

lemma middle_bits (b c : Bool) :
    (if sideHue 1 b = sideHue 2 c then (1:ℤ) else 0) = if b = c then 0 else 1 := by
  cases b <;> cases c <;> decide

end Frontier

end Xinghan.Plane
