import RimProbeArcBarrier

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

def pairMark (L : V → V → Prop) (p : Fin 5 → V) (s : Fin 5) :=
  pentCount L (ringShift p s) (false,false)

lemma change_twin (L : V → V → Prop) (p : Fin 5 → V) (s : Fin 5) :
    pentCount L (ringShift p s) (true,false) = pairMark L p (s+1) := by
  let σ := perm6 q1 q2 q0 q3 (palette q2 q0 q1 q3) ⟨rfl,rfl,rfl,rfl⟩
  have h : σ ∘ ringShift (pentCode (true,false)) 1 = pentCode (false,false) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  change readCount L (ringShift p s) (pentCode (true,false)) =
    readCount L (ringShift p (s+1)) (pentCode (false,false))
  rw [← read_shift L _ 1,read_relabel _ _ _ σ,two_shifts,h]

lemma twin_weight (h : FiveBand L p) (s : Fin 5) :
    twinTrace L p s ↔ 0 < pairMark L p s := by
  apply trace_to_count h s
  intro i
  have w : s+i = s ↔ i = 0 :=
    ⟨fun r => add_left_cancel (r.trans (add_zero s).symm),fun q => q.symm ▸ add_zero s⟩
  rw [twoSpots,w,nxt,add_right_inj]
  exact (show ∀ j, spot (pentCode (false,false)) j ↔ j = 0 ∨ j = 1 by unfold spot; decide) i

theorem FiveCap.transfer (h : FiveCap L Q S x p) (i : Fin 5) :
    pairMark L p i + oneMark L p (i+2) = pairMark L p (i+1) + oneMark L p i := by
  have a := pent_grid (h.rim.rotate i) (h.disk i)
  rw [change_mark,change_twin] at a
  exact a

def residual (L : V → V → Prop) (p : Fin 5 → V) (i : Fin 5) : ℤ :=
  pairMark L p i - oneMark L p i - oneMark L p (i+1)

theorem FiveCap.residual_constant (h : FiveCap L Q S x p) (i j : Fin 5) :
    residual L p i = residual L p j := by
  have step (s) : residual L p s = residual L p (nxt s) := by
    have w := h.transfer s
    unfold residual nxt
    rw [show s+1+1 = s+2 from add_assoc _ _ _]
    omega
  have all (s) (a : residual L p i = residual L p s) := a.trans (step s)
  rcases around_five i j with rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact step _
  · exact all _ (step _)
  · exact all _ (all _ (step _))
  exact all _ (all _ (all _ (step _)))

end Frontier

end Xinghan.Plane
