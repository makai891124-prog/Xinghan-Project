import RimProbeArcDifference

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

/-- A failed return at one specified spoke forces the other four to
    succeed somewhere exactly when the five single-mark counts vary. -/
theorem FullFan.recovery (hr : Neighbours R) (hd : Drawn R) (hs : CoversNames R S)
    (h : FullFan R x p) (s : Fin 5) :
    CanUse R Quad ↔ (0 < pairMark (omitAt R x) p s ∨
      ∃ i j, oneMark (omitAt R x) p i ≠ oneMark (omitAt R x) p j) := by
  let L := omitAt R x
  have v := (h.cap_of_drawing hr hd hs).flat_iff
  rw [h.exit_iff hr]
  constructor
  · rintro ⟨i,t⟩
    by_cases m : ∀ i j, oneMark L p i = oneMark L p j
    · left
      rw [←v.mpr m i s]
      exact t
    right
    exact by_contra fun n => m (fun i j => by_contra fun d => n ⟨i,j,d⟩)
  rintro (d|⟨i,j,d⟩)
  · exact ⟨s,d⟩
  by_contra no
  have blank (s) : pairMark L p s = 0 :=
    le_antisymm (le_of_not_gt (fun m => no ⟨s,m⟩)) (pair_bound L p s)
  exact d (v.mp (fun i j => (blank i).trans (blank j).symm) i j)

theorem FullFan.strict_gain (hr : Neighbours R) (hd : Drawn R) (hs : CoversNames R S)
    (h : FullFan R x p) (i j : Fin 5)
    (a : pairSum (omitAt R x) p j < pairSum (omitAt R x) p i) :
    0 < pairMark (omitAt R x) p i ∧ CanUse R Quad := by
  have r := (h.cap_of_drawing hr hd hs).excursion i j
  have b : 0 < pairMark (omitAt R x) p i := by omega
  exact ⟨b,(h.exit_iff hr).mpr ⟨i,b⟩⟩

theorem FullFan.at_spoke (hr : Neighbours R) (h : FullFan R x p) (s : Fin 5) :
    0 < pairMark (omitAt R x) p s →
    alternating (contractAt R x (p s)) (p (s+1)) (p (s+2)) (p (s+3)) (p (s+4)) := by
  intro t
  obtain ⟨f,m,r⟩ := pentCount.pos.mp t
  have val (i) : f (p (s+i)) = pentCode (false,false) i := congrFun r i
  refine ⟨f,(h.merge_iff hr).mpr ⟨m,?_⟩,(val 1).trans (val 3).symm,
    (val 2).trans (val 4).symm⟩
  intro i a
  obtain ⟨j,rfl⟩ : ∃ j, s+j = i := ⟨i-s,by abel⟩
  have b : j ≠ 0 := fun t => a (by rw [t,add_zero])
  have g := val 0
  rw [add_zero] at g
  rw [g,val]
  exact (show ∀ j, j ≠ 0 → pentCode (false,false) 0 ≠ pentCode (false,false) j by decide) j b

end Frontier

end Xinghan.Plane
