import RimProbeRestricted

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}

variable {R : V → V → Prop} {f g : V → Hue}
variable {a b c d : V} {x y : Hue}

lemma entry_range (p : Prop) : 0 ≤ entry p ∧ entry p ≤ 1 := by
  by_cases h : p <;> simp [entry,h]

lemma score_range (P : Hue → Prop) (x : Hue) : -1 ≤ scoreAt P x ∧ scoreAt P x ≤ 2 := by
  obtain ⟨a,b⟩ := entry_range (P x)
  obtain ⟨c,d⟩ := entry_range (P q2)
  obtain ⟨e,g⟩ := entry_range (P q3)
  unfold scoreAt
  omega

lemma product_floor {x y : ℤ} (a : -1 ≤ x ∧ x ≤ 2) (b : -1 ≤ y ∧ y ≤ 2) :
    -2 ≤ x*y := by
  by_cases e : x < 0
  · rw [show x = -1 by omega,neg_one_mul]
    omega
  by_cases h : y < 0
  · rw [show y = -1 by omega,mul_neg_one]
    omega
  exact le_trans (by decide : (-2:ℤ) ≤ 0) (mul_nonneg (not_lt.mp e) (not_lt.mp h))

lemma debt {J : Type} (F : Finset J) (p : J → ℤ)
    (w : ∀ i ∈ F, -2 ≤ p i) (b : ℤ) (h : ∑ i ∈ F, p i = -2*b) :
    b ≤ ((F.filter (fun i => p i < 0)).card : ℤ) := by
  rw [← Finset.sum_boole]
  have q : ∑ i ∈ F, (-2:ℤ)*(if p i < 0 then 1 else 0) ≤ ∑ i ∈ F, p i := by
    apply Finset.sum_le_sum
    intro i v
    obtain e := w i v
    split <;> omega
  rw [← Finset.mul_sum] at q
  omega

variable [Fintype V]

theorem Patch.required_debt (z : Patch (allEdges R) u T)
    (pr : ∀ f ∈ T, Kempe.Proper R f) (b : T.Nonempty) (d : Injective u) :
    scale u T ≤ (((frozen u T).filter (fun f => bias R u f < 0)).card : ℤ) :=
  debt _ _ (fun _ _ => product_floor (score_range _ _) (score_range _ _))
    _ (z.sector_sum pr b d)

theorem Patch.rim_block (z : Patch (allEdges R) u T)
    (pr : ∀ f ∈ T, Kempe.Proper R f) (b : T.Nonempty) (d : Injective u) :
    ¬Thin R (u 2) (u 1) (u 3) ∨ ¬Thin R (u 5) (u 0) (u 4) := by
  obtain ⟨g,m,w⟩ := z.opposite pr b d
  have a := (rest_mem.mp (frozen_open pr m)).2
  rcases bad_factor w with ⟨r,_⟩|⟨_,r⟩
  · exact .inl (blocks_left a r)
  · exact .inr (blocks_right a r)

theorem diamond_return (z : Hex R u) (d : Injective u)
    (s : Thin R (u 2) (u 1) (u 3)) (t : Thin R (u 5) (u 0) (u 4))
    (p : Kempe.Proper R f) :
    ∃ g, connect (inkStep R) f g ∧ ∃ x y, Kempe.Proper (putTwo R u) (writeBoth g x y) := by
  have a : ∀ g ∈ sector R f, Kempe.Proper R g := fun _ v => turns_keep p (sector_mem.mp v)
  have h : ¬ Sealed u (sector R f) := by
    intro r
    have v := z.to_patch a (sector_stable R f) r
    exact (v.rim_block a ⟨f,sector_mem.mpr (connect_refl _)⟩ d).elim (· s) (· t)
  simp only [Sealed,not_forall,not_not,exists_prop] at h
  obtain ⟨g,m,x,y,k⟩ := h
  exact ⟨g,sector_mem.mp m,x,y,fill (a _ m) k⟩

end Frontier

end Xinghan.Plane
