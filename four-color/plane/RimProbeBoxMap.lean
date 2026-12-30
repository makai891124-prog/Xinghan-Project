import RimProbeBoxEuler

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {D V A F : Type}
variable {h : (F × Fin 3) ≃ (A × Bool)} {e : A → V × V}

def flipArc (v : A × Bool) := (v.1,!v.2)

def roll3 (v : F × Fin 3) := (v.1,v.2+1)

lemma roll3.third (v : F × Fin 3) : roll3 (roll3 (roll3 v)) = v := by
  have t : ∀ j : Fin 3, j+1+1+1 = j := by decide
  exact Prod.ext rfl (t _)

def reverseArc (h : (F × Fin 3) ≃ (A × Bool)) (v : F × Fin 3) := h.symm (flipArc (h v))

lemma reverseArc.twice (h : (F × Fin 3) ≃ (A × Bool)) (v : F × Fin 3) :
    reverseArc h (reverseArc h v) = v := by
  simp [reverseArc,flipArc]

def triMap (h : (F × Fin 3) ≃ (A × Bool)) : Hypermap (F × Fin 3) where
  edge := reverseArc h
  node := fun v => roll3 (roll3 v)
  face := fun v => roll3 (reverseArc h v)
  edgeK v := by rw [reverseArc.twice,roll3.third]

def arcStart (e : A → V × V) (p : A × Bool) := if p.2 then (e p.1).2 else (e p.1).1

def triangleNames (h : (F × Fin 3) ≃ (A × Bool)) (e : A → V × V) := arcStart e ∘ h

def follows (H : F × Fin 3 → A × Bool) (e : A → V × V) : Prop :=
  ∀ i, arcStart e (H (roll3 i)) = arcStart e (flipArc (H i))

theorem follows.names (g : follows h e) (i : F × Fin 3) :
    triangleNames h e ((triMap h).face i) = triangleNames h e i := by
  change arcStart e (h (roll3 (reverseArc h i))) = arcStart e (h i)
  rw [g (reverseArc h i),reverseArc,h.apply_symm_apply]
  simp [flipArc]
end Frontier

end Xinghan.Plane
