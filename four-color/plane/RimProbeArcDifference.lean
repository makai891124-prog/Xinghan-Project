import RimProbeArcCounts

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

variable [Fintype V]

theorem FullFan.exit_iff (hr : Neighbours R) (h : FullFan R x p) :
    CanUse R Quad ↔ ∃ i, 0 < pairMark (omitAt R x) p i := by
  constructor
  · intro v
    obtain ⟨f,m⟩ := palette_iff.mp v
    have k : spareColour (omitAt R x) p :=
      ⟨f,fun _ _ t => m _ _ t.2.2,f x,fun s => m _ _ (h.spoke s)⟩
    obtain ⟨i,t⟩ := spare_twin (h.omission hr) k
    exact ⟨i,(twin_weight (h.omission hr) i).mp t⟩
  rintro ⟨i,b⟩
  obtain ⟨f,t,k⟩ := pentCount.pos.mp b
  refine split_paint (c:=q3) hr ?_ t
  intro v e
  obtain ⟨j,rfl⟩ := (h.rotate_five i).full _ e
  change (f ∘ ringShift p i) j ≠ q3
  rw [k]
  exact (show ∀ j, pentCode (false,false) j ≠ q3 by decide) j

omit [Fintype V] in
lemma FullFan.cap_of_drawing (hr : Neighbours R) (hd : Drawn R) (hs : CoversNames R S)
    (h : FullFan R x p) : FiveCap (omitAt R x) R S x p :=
  ⟨hr,hd,hs,h.omission hr,h.spoke,fun _ _ e => e.2.2,fun _ _ e => ⟨e.1,e.2.1⟩⟩

lemma pair_bound (L : V → V → Prop) (p : Fin 5 → V) (i : Fin 5) : 0 ≤ pairMark L p i :=
  pent_never_negative _ _ _

def pairSum (L : V → V → Prop) (p : Fin 5 → V) (i : Fin 5) :=
  oneMark L p i + oneMark L p (i+1)

theorem FiveCap.excursion (h : FiveCap L Q S x p) (i j : Fin 5) :
    pairSum L p i - pairSum L p j ≤ pairMark L p i := by
  have d := h.residual_constant i j
  have b := pair_bound L p j
  unfold residual at d
  unfold pairSum
  omega

theorem FiveCap.flat_iff (h : FiveCap L Q S x p) :
    (∀ i j, pairMark L p i = pairMark L p j) ↔
      (∀ i j, oneMark L p i = oneMark L p j) := by
  constructor
  · intro e
    have step (k : Fin 5) : oneMark L p (k+2) = oneMark L p k := by
      have t := h.transfer k
      rw [e k (k+1)] at t
      exact add_left_cancel t
    intro i j
    have a (k : Fin 5) : oneMark L p k = oneMark L p (nxt k) := by
      have g : ∀ k : Fin 5, k+2+2+2 = nxt k := by decide
      rw [← g]
      exact (step k).symm.trans ((step _).symm.trans (step _).symm)
    have t (s) (d : oneMark L p i = oneMark L p s) := d.trans (a s)
    rcases around_five i j with rfl|rfl|rfl|rfl|rfl
    · rfl
    · exact a _
    · exact t _ (a _)
    · exact t _ (t _ (a _))
    exact t _ (t _ (t _ (a _)))
  intro e i j
  have r := h.residual_constant i j
  unfold residual at r
  rw [e i j,e (i+1) (j+1)] at r
  omega

end Frontier

end Xinghan.Plane
