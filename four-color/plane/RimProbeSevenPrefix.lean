import RimProbeTriangleDisk

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {u : Fin 7 → V} {T : Tables V} {E : Finset (V × V)}

def prefix7 (w : Seven) (k : ℕ) (i : Fin 7) :=
  if i.val < k then invert false (w i) else w i

lemma prefix7_eq (w : Seven) (k : ℕ) :
    prefix7 w k = untilAt false (fun i => i.val < k) w := by
  funext i
  by_cases a : i.val < k <;> simp [prefix7,untilAt,a]

def gate7 (u : Fin 7 → V) (T : Tables V) (w : Seven) (b : Bool) (i : Fin 7) :=
  if (w i).1 = b then
    weightAt u T (prefix7 w (i.val+1)) - weightAt u T (prefix7 w i.val)
  else 0

theorem TriangleDisk.gate [Fintype V] (h : TriangleDisk E u T) (w : Seven) (b : Bool) :
    ∑ i, gate7 u T w b i = 0 := by
  let s := fun c => if c = b then (1 : ℤ) else 0
  have r := sub_eq_zero.mpr (prefix_conservation h.disk h.flex false s w)
  rw [← Finset.sum_sub_distrib] at r
  refine Eq.trans ?_ r
  apply Finset.sum_congr rfl
  intro i _
  by_cases m : (w i).1 = b <;> simp [gate7,prefix7_eq,s,lane,m]

theorem TriangleDisk.cut [Fintype V] (h : TriangleDisk E u T) (w : Seven) (b : Bool) :
    gate7 u T w b 0 + (gate7 u T w b 1 + (gate7 u T w b 2 +
      (gate7 u T w b 3 + (gate7 u T w b 4 + (gate7 u T w b 5 + gate7 u T w b 6))))) = 0 := by
  have v := h.gate w b
  rw [show (Finset.univ : Finset (Fin 7)) = {0,1,2,3,4,5,6} from by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_singleton] at v
  exact v

end Frontier

end Xinghan.Plane
