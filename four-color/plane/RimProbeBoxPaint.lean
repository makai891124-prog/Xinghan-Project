import RimProbeBoxBelt

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I : Type} {s : I → I}

def beltPaint : Belt I → Hue
  | .inl false => q1
  | .inl true => q0
  | .inr (_,0) => q0
  | .inr (_,1) => q2
  | .inr (_,_) => q3

lemma beltEdge.inj (s : I → I) : Injective (Function.uncurry (beltEdge s)) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ h
  have d := congrArg readPeg (show beltEdge s i j = beltEdge s a b from h)
  rw [inverse,inverse] at d
  exact Option.some.inj d

lemma beltGate.apart (s : I → I) : gateApart (beltGate s) := by
  intro i
  apply five_all
  exact ⟨fun h => (show q1 ≠ q0 by decide) (congrArg beltPaint h),
    fun h => (show q0 ≠ q2 by decide) (congrArg beltPaint h),
    fun h => (show q2 ≠ q3 by decide) (congrArg beltPaint h),
    fun h => (show q3 ≠ q0 by decide) (congrArg beltPaint h),
    fun h => (show q0 ≠ q1 by decide) (congrArg beltPaint h)⟩

variable [Fintype I]

def beltBase (s : I → I) :=
  Finset.univ.image (Function.uncurry (beltEdge s))

lemma beltBase.card (s : I → I) : (beltBase s).card = Fintype.card I * 7 := by
  simp [beltBase,Finset.card_image_of_injective _ (beltEdge.inj s),Fintype.card_prod]

lemma beltBase.painted (s : I → I) : (legalPanel (beltBase s)).Nonempty := by
  refine ⟨beltPaint,legalPanel.mem.mpr ?_⟩
  intro e d
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp d
  have k : ∀ e, beltPaint (beltEdge s i e).1 ≠ beltPaint (beltEdge s i e).2 := by
    apply belt_slots
    exact ⟨show q1 ≠ q0 by decide,
      show q0 ≠ q2 by decide,
      show q2 ≠ q3 by decide,
      show q3 ≠ q0 by decide,
      show q3 ≠ q2 by decide,
      show q2 ≠ q0 by decide,
      show q3 ≠ q0 by decide⟩
  exact k j
