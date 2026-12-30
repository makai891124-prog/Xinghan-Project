import RimProbePanelCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable {γ δ η : Fin 5 → Bool}

open Xinghan.Ten
variable {J : V → Stamp} {A : Time → V → Hue}

variable {B : ℕ → V → Hue}
variable {c₀ : Hue}

variable {t : Time} {b₀ : Hue}

theorem SealedDisk.actual_move (z : SealedDisk E p T)
    (d : f ∈ T) (b : f ∘ p = lockB) :
    let g := sideMove E p (inSide (2:Fin 5) 4) f
    g ∈ T ∧ g ∘ p = stepWord ∧ ∀ v, keepsLast (f v) (g v) := by
  have a : twoPosts 2 4 lockB := by unfold twoPosts;decide
  have c : otherArc 2 4 (inSide (2:Fin 5) 4) := ⟨by decide,Or.inl rfl⟩
  have y := z.move a c (k:=0) (by unfold inSide;decide) rfl d b
  refine ⟨y.1,y.2.1.trans ?_,?_⟩
  · funext i
    unfold untilAt
    split
    · exact (by unfold inSide;decide :
        ∀ i : Fin 5, inSide 2 4 i → invert false (lockB i) = stepWord i) i ‹_›
    exact (by unfold inSide;decide :
        ∀ i : Fin 5, ¬inSide 2 4 i → lockB i = stepWord i) i ‹_›
  intro v
  let L := liftDisk (sameChain E (firstMap f)) p (fun i => inSide 2 4 i ∧ live (Fin 5) i)
  change keepsLast (f v) (untilAt false L f v)
  unfold untilAt
  split
  · next t =>
    obtain ⟨i,w,k⟩ := t
    have u : (f v).1 = false := (chain_value (p:=firstMap f) k).symm.trans
      ((congrArg Prod.fst (congrFun b i)).trans (c.off a w.1))
    exact (by unfold keepsLast;decide : ∀ t : Hue, t.1 = false →
      keepsLast t (invert false t)) _ u
  exact ⟨Iff.rfl,Iff.rfl⟩

def clockChange (E : Finset (V × V)) (p : Fin 5 → V) (t : Time) (f : V → Hue) :=
  backName ∘ sideMove E (ringShift p (tickAt t)) (inSide (2:Fin 5) 4) f

lemma clockChange_inj (E : Finset (V × V)) (p : Fin 5 → V) (t : Time) :
    Injective (clockChange E p t) := by
  intro f g a
  apply (sideUndo E (ringShift p (tickAt t)) (inSide (2:Fin 5) 4)).injective
  exact funext fun i => backName.injective (congrFun a i)

theorem FiveViews.clock_step (h : FiveViews E p y T)
    (m : f ∈ timed T p y β t) :
    clockChange E p t f ∈ timed T p y β (t+1) ∧
    ∀ v, (f v = q2 ↔ clockChange E p t f v = q1) ∧
      (f v = q3 ↔ clockChange E p t f v = q2) := by
  obtain ⟨a,c,_⟩ := orbit_mem.mp m
  have w : f ∘ ringShift p (tickAt t) = lockB := funext c
  obtain ⟨r,o,l⟩ := (h.sealed _).actual_move a w
  constructor
  · rw [timed,tick_step,beat_step]
    exact h.step_bits m r o l
  intro v
  exact (by unfold keepsLast;decide : ∀ a b : Hue, keepsLast a b →
    (a = q2 ↔ backName b = q1) ∧ (a = q3 ↔ backName b = q2)) _ _ (l v)
end Frontier

end Xinghan.Plane
