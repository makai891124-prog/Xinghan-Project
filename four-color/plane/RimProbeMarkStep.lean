import RimProbeMarkCount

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

def oneMark (L : V → V → Prop) (p : Fin 5 → V) (s : Fin 5) :=
  pentCount L (ringShift p s) (false,true)

lemma change_mark (L : V → V → Prop) (p : Fin 5 → V) (s : Fin 5) :
    pentCount L (ringShift p s) (true,true) = oneMark L p (s+2) := by
  let σ := perm6 q3 q0 q1 q2 (palette q1 q2 q3 q0) ⟨rfl,rfl,rfl,rfl⟩
  have h : σ ∘ ringShift (pentCode (true,true)) 2 = pentCode (false,true) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  change readCount L (ringShift p s) (pentCode (true,true)) =
    readCount L (ringShift p (s+2)) (pentCode (false,true))
  rw [← read_shift L _ 2,read_relabel _ _ _ σ,two_shifts,h]

lemma no_missing_mark (z : CriticalNet R S) (h : FullFan R x p) (b : Bool) :
    pentCount (omitAt R x) p (b,false) = 0 := by
  have n := pent_never_negative (omitAt R x) p (b,false)
  by_contra d
  have r : 0 < pentCount (omitAt R x) p (b,false) := by omega
  obtain ⟨f,t,y⟩ := pentCount.pos.mp r
  apply z.failure (split_paint (c:=q3) z.simple ?_ t)
  intro v e
  obtain ⟨i,rfl⟩ := h.full _ e
  change (f ∘ p) i ≠ q3
  rw [y]
  match i with
  | 0 => exact (by decide : q1 ≠ q3)
  | 1 => exact (by decide : q0 ≠ q3)
  | 2 | 4 => exact (by decide : q2 ≠ q3)
  | 3 => exact fun h => Bool.false_ne_true (congrArg Prod.fst h)

omit [Fintype V] in
lemma FullFan.omission (hr : Neighbours R) (h : FullFan R x p) :
    FiveBand (omitAt R x) p :=
  ⟨h.inj,fun i => ⟨no_apex_on_rim hr h.toApexRim _,no_apex_on_rim hr h.toApexRim _,
    h.next_five i⟩⟩

lemma FullFan.mark_step (z : CriticalNet R S) (h : FullFan R x p) (s : Fin 5) :
    oneMark (omitAt R x) p (s+2) = oneMark (omitAt R x) p s := by
  have k := h.rotate_five s
  have g := apex_disk (L:=omitAt R x) z.simple z.drawn k.toApexRim
    (fun _ _ e => e.2.2) (fun _ _ e => ⟨e.1,e.2.1⟩)
  have t := pent_grid (k.omission z.simple) g
  rw [no_missing_mark z k false,no_missing_mark z k true,zero_add,zero_add,
    change_mark] at t
  exact t

end Frontier

end Xinghan.Plane
