import RimProbeCommon

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


lemma make0 {t : Six} (k : shared t = 2) (g : weightAt u T t = 0) : Law u T t := by
  rw [Law,g,k]
  norm_num

lemma make1 {t : Six} (k : shared t = 3) (g : weightAt u T t = scale u T) : Law u T t := by
  rw [Law,g,k]
  norm_num

lemma make2 {t : Six} (k : shared t = 4) (g : weightAt u T t = 2 * scale u T) : Law u T t := by
  rw [Law,g,k]
  norm_num

def Named (P : Six → Prop) : Prop :=
  P (six q0 q1 q0 q1 q0 q1) ∧
  P (six q0 q1 q0 q1 q0 q2) ∧
  P (six q0 q1 q0 q1 q2 q1) ∧
  P (six q0 q1 q0 q1 q2 q3) ∧
  P (six q0 q1 q0 q2 q0 q1) ∧
  P (six q0 q1 q0 q2 q0 q2) ∧
  P (six q0 q1 q0 q2 q0 q3) ∧
  P (six q0 q1 q0 q2 q1 q2) ∧
  P (six q0 q1 q0 q2 q1 q3) ∧
  P (six q0 q1 q0 q2 q3 q1) ∧
  P (six q0 q1 q0 q2 q3 q2) ∧
  P (six q0 q1 q2 q0 q1 q2) ∧
  P (six q0 q1 q2 q0 q1 q3) ∧
  P (six q0 q1 q2 q0 q2 q1) ∧
  P (six q0 q1 q2 q0 q2 q3) ∧
  P (six q0 q1 q2 q0 q3 q1) ∧
  P (six q0 q1 q2 q0 q3 q2) ∧
  P (six q0 q1 q2 q1 q0 q1) ∧
  P (six q0 q1 q2 q1 q0 q2) ∧
  P (six q0 q1 q2 q1 q0 q3) ∧
  P (six q0 q1 q2 q1 q2 q1) ∧
  P (six q0 q1 q2 q1 q2 q3) ∧
  P (six q0 q1 q2 q1 q3 q1) ∧
  P (six q0 q1 q2 q1 q3 q2) ∧
  P (six q0 q1 q2 q3 q0 q1) ∧
  P (six q0 q1 q2 q3 q0 q2) ∧
  P (six q0 q1 q2 q3 q0 q3) ∧
  P (six q0 q1 q2 q3 q1 q2) ∧
  P (six q0 q1 q2 q3 q1 q3) ∧
  P (six q0 q1 q2 q3 q2 q1) ∧
  P (six q0 q1 q2 q3 q2 q3)

set_option maxHeartbeats 1200000 in
theorem Patch.named (h : Patch E u T) : Named (Law u T) := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17⟩ := h.rigid
  exact ⟨make0 (t:=(six q0 q1 q0 q1 q0 q1)) (by decide) (h.blank q3 q2 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩),
    make1 (t:=(six q0 q1 q0 q1 q0 q2)) (by decide) e0,
    make0 (t:=(six q0 q1 q0 q1 q2 q1)) (by decide) (h.blank q2 q3 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩),
    make1 (t:=(six q0 q1 q0 q1 q2 q3)) (by decide) e1,
    make0 (t:=(six q0 q1 q0 q2 q0 q1)) (by decide) (h.blank q2 q3 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩),
    make0 (t:=(six q0 q1 q0 q2 q0 q2)) (by decide) (h.blank q3 q1 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩),
    make0 (t:=(six q0 q1 q0 q2 q0 q3)) (by decide) (h.blank q2 q1 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩),
    make1 (t:=(six q0 q1 q0 q2 q1 q2)) (by decide) e2,
    make1 (t:=(six q0 q1 q0 q2 q1 q3)) (by decide) e3,
    make0 (t:=(six q0 q1 q0 q2 q3 q1)) (by decide) e4,
    make0 (t:=(six q0 q1 q0 q2 q3 q2)) (by decide) (h.blank q3 q1 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩),
    make1 (t:=(six q0 q1 q2 q0 q1 q2)) (by decide) e5,
    make2 (t:=(six q0 q1 q2 q0 q1 q3)) (by decide) e6,
    make1 (t:=(six q0 q1 q2 q0 q2 q1)) (by decide) e7,
    make1 (t:=(six q0 q1 q2 q0 q2 q3)) (by decide) e8,
    make1 (t:=(six q0 q1 q2 q0 q3 q1)) (by decide) e9,
    make0 (t:=(six q0 q1 q2 q0 q3 q2)) (by decide) (h.blank q3 q1 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩),
    make1 (t:=(six q0 q1 q2 q1 q0 q1)) (by decide) e10,
    make1 (t:=(six q0 q1 q2 q1 q0 q2)) (by decide) e11,
    make2 (t:=(six q0 q1 q2 q1 q0 q3)) (by decide) e12,
    make0 (t:=(six q0 q1 q2 q1 q2 q1)) (by decide) (h.blank q3 q0 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩),
    make1 (t:=(six q0 q1 q2 q1 q2 q3)) (by decide) e13,
    make0 (t:=(six q0 q1 q2 q1 q3 q1)) (by decide) (h.blank q3 q0 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩),
    make0 (t:=(six q0 q1 q2 q1 q3 q2)) (by decide) (h.blank q3 q0 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩),
    make1 (t:=(six q0 q1 q2 q3 q0 q1)) (by decide) e14,
    make0 (t:=(six q0 q1 q2 q3 q0 q2)) (by decide) (h.blank q3 q1 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩),
    make1 (t:=(six q0 q1 q2 q3 q0 q3)) (by decide) e15,
    make0 (t:=(six q0 q1 q2 q3 q1 q2)) (by decide) (h.blank q3 q0 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩),
    make1 (t:=(six q0 q1 q2 q3 q1 q3)) (by decide) e16,
    make0 (t:=(six q0 q1 q2 q3 q2 q1)) (by decide) (h.blank q3 q0 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩),
    make0 (t:=(six q0 q1 q2 q3 q2 q3)) (by decide) e17⟩

end Frontier

end Xinghan.Plane
