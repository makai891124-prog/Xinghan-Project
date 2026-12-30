import RimProbeRigid

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


def west (t : Six) : Finset Hue := {t 5,t 0,t 1,t 2}
def east (t : Six) : Finset Hue := {t 2,t 3,t 4,t 5}
def shared (t : Six) : ℕ := (west t ∩ east t).card
def Law (u : Fin 6 → V) (T : Tables V) (t : Six) : Prop :=
  weightAt u T t = (↑(shared t) - 2) * scale u T

lemma shared_relabel (σ : Hue ≃ Hue) (t : Six) : shared (σ ∘ t) = shared t := by
  have x : west (σ ∘ t) = (west t).map σ.toEmbedding := by
    simp only [west,comp_apply,Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding]
  have y : east (σ ∘ t) = (east t).map σ.toEmbedding := by
    simp only [east,comp_apply,Finset.map_insert,Finset.map_singleton,Equiv.coe_toEmbedding]
  rw [shared,x,y,← Finset.map_inter,Finset.card_map]
  rfl

lemma Patch.lift (h : Patch E u T) (σ : Hue ≃ Hue) {t : Six} (v : Law u T (σ ∘ t)) :
    Law u T t := by
  rw [Law] at v ⊢
  rw [shared_relabel] at v
  rw [h.rename_eq σ t]
  exact v

lemma near_relabel (σ : Hue ≃ Hue) {t : Six} (v : nearSix t) : nearSix (σ ∘ t) := by
  simpa only [nearSix,comp_apply,ne_eq,Equiv.apply_eq_iff_eq] using v

lemma name_two (a b : Hue) (h : a ≠ b) :
    ∃ σ : Hue ≃ Hue, σ a = q0 ∧ σ b = q1 := by
  let τ := Equiv.swap a q0
  have g : τ a = q0 := Equiv.swap_apply_left _ _
  have q : q0 ≠ τ b := by rw [← g];exact τ.injective.ne h
  refine ⟨τ.trans (Equiv.swap (τ b) q1),?_,Equiv.swap_apply_left _ _⟩
  change Equiv.swap (τ b) q1 (τ a) = q0
  rw [g,Equiv.swap_apply_of_ne_of_ne q (by decide)]

lemma palette_exhaust (x : Hue) : x = q0 ∨ x = q1 ∨ x = q2 ∨ x = q3 := by
  rcases x with ⟨_|_,_|_⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

def third (x : Hue) := x ≠ q0 ∧ x ≠ q1

lemma third_either {x : Hue} (a : third x) : x = q2 ∨ x = q3 := by
  rcases palette_exhaust x with g|g|g
  · exact (a.1 g).elim
  · exact (a.2 g).elim
  · exact g

lemma shift_third {x : Hue} (a : third x) :
    ∃ σ : Hue ≃ Hue, σ q0 = q0 ∧ σ q1 = q1 ∧ σ x = q2 :=
  ⟨Equiv.swap x q2,Equiv.swap_apply_of_ne_of_ne (Ne.symm a.1) (by decide),
    Equiv.swap_apply_of_ne_of_ne (Ne.symm a.2) (by decide),Equiv.swap_apply_left _ _⟩

end Frontier

end Xinghan.Plane
