import RimProbePowerPositions

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I : Type} {a b c d : Hue} {f : (I → Hue) → Hue} {x y : I → Hue}

variable [Fintype I] {S T : Finset I}

theorem choosesInk.inter (k : combines f) (p : choosesInk f S) (r : choosesInk f T) :
    choosesInk f (S ∩ T) := by
  let w := fun i => if i ∈ S then (if i ∈ T then q0 else q1) else q2
  obtain ⟨c,t⟩ := k.all (f w)
  obtain ⟨i,g,l⟩ := p.follows k w c t.symm
  obtain ⟨j,h,v⟩ := r.follows k w c t.symm
  have u : c = q0 := by
    by_cases e : j ∈ S
    · simpa only [w,ite_eq_left h,ite_eq_left e] using v.symm
    rw [show w j = q2 by simp [w,e]] at v
    rw [← v] at l
    by_cases a : i ∈ T
    · exact False.elim ((by decide : q0 ≠ q2) (by simpa [w,g,a] using l))
    exact False.elim ((by decide : q1 ≠ q2) (by simpa [w,g,a] using l))
  have m : inkPositions w c = S ∩ T := by
    ext b
    rw [inkPositions.iff,Finset.mem_inter,u]
    by_cases e : b ∈ S <;> by_cases a : b ∈ T <;>
      simp [w,e,a,show q1 ≠ q0 by decide,show q2 ≠ q0 by decide]
  rw [← m]
  exact k.positions t.symm

theorem combines.project (k : combines f) :
    ∃ i, ∀ x, f x = barInk f (x i) := by
  let Z := Finset.univ.filter (choosesInk f)
  have wz (A : Finset I) : A ∈ Z ↔ choosesInk f A := by simp only [Z,Finset.mem_filter,Finset.mem_univ,true_and]
  have n : Z.Nonempty := ⟨_,(wz _).mpr (k.positions (x:=fun _ => q0) (a:=q0) rfl)⟩
  obtain ⟨S,u,v⟩ := Finset.exists_min_image Z Finset.card n
  have w := (wz S).mp u
  obtain ⟨i,y,_⟩ := w.meet w k
  refine ⟨i,fun x => ?_⟩
  obtain ⟨c,m⟩ := k.all (f x)
  have e := k.positions m.symm
  have a := v _ ((wz _).mpr (w.inter k e))
  have b := Finset.eq_of_subset_of_card_le Finset.inter_subset_left a
  have t := Finset.mem_inter.mp (b.symm ▸ y : i ∈ S ∩ inkPositions x c)
  rw [inkPositions.iff.mp t.2,m]
end Frontier

end Xinghan.Plane
