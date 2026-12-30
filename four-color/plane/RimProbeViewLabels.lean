import RimProbeViewAdvance

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {π ρ : Fin 5 → Hue → Hue} {i j k : Fin 5} {Z : Fin 5 → Prop}

variable {y : Fin 5 → V} {β γ : Fin 5 → Bool} {s r : Fin 5}

lemma FiveViews.record (h : FiveViews E p y T) (d : f ∈ T)
    (a : f ∘ ringShift p s = lockB) : ∃ β, f ∈ orbitRows T p y s β := by
  have u (i) := h.proper f d (s+i)
  have t (i) : ∃ b, sideHue i b = f (y (s+i)) := by
    apply sideHue_cover
    · rw [← a]
      exact (u i).1
    rw [← a,comp_apply,ringShift,← add_assoc]
    exact (u i).2
  choose w v using t
  refine ⟨fun i => w (i-s),orbit_mem.mpr ⟨d,fun i => congrFun a i,fun i => ?_⟩⟩
  simpa only [add_sub_cancel_left] using (v i).symm

lemma label_unique (a : f ∈ orbitRows T p y s β) (d : f ∈ orbitRows T p y s γ) : β = γ := by
  funext i
  have v := (orbit_mem.mp a).2.2 (i-s)
  have w := (orbit_mem.mp d).2.2 (i-s)
  simpa only [show s+(i-s) = i by simp] using sideHue_inj _ _ _ (v.symm.trans w)

def allViews (T : Tables V) (p y : Fin 5 → V) (β : Fin 5 → Bool) :=
  ∀ s, (orbitRows T p y s β).Nonempty ∧ (orbitRows T p y s (oppositeBits β)).Nonempty

theorem FiveViews.extend (h : FiveViews E p y T) (d : (orbitRows T p y s β).Nonempty) :
    allViews T p y β := by
  intro r
  have c := Finset.card_pos.mpr d
  rw [h.same s r β] at c
  exact ⟨Finset.card_pos.mp c,Finset.card_pos.mp (by rwa [← h.opposite])⟩

theorem FiveViews.witness (h : FiveViews E p y T) (d : f ∈ T)
    (a : goodWord (f ∘ p)) :
    ∃ β, allViews T p y β := by
  obtain ⟨s,σ,u⟩ := full_pattern a (by
    have e : ringShift p 0 = p := funext fun j => congrArg p (zero_add j)
    have q := (h.sealed 0).full f d
    rwa [e] at q)
  have g := (h.sealed 0).rename σ.symm _ d
  have e : (σ.symm ∘ f) ∘ ringShift p s = lockB :=
    funext fun i => (congrArg σ.symm (congrFun u i)).trans (σ.symm_apply_apply _)
  obtain ⟨β,t⟩ := h.record g e
  exact ⟨β,h.extend ⟨_,t⟩⟩

end Frontier

end Xinghan.Plane
