import RimProbeSpotLink

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable [Fintype V]

theorem FullFan.spot_total (h : FullFan R x p) (z : CriticalNet R S) :
    ((holes R x).card : ℤ) = 120 * (labelsOn (holes R x) p 0).card := by
  have l : x ∈ degreeFive R S := Finset.mem_filter.mpr ⟨(z.names _ _ (h.spoke 0)).1,h.card z⟩
  have e : Shared (asGraph z.simple) x (p 2) (p 1) (p 3) :=
    ⟨h.spoke _,h.spoke _,h.spoke _,z.simple.back _ _ (h.next_five 1),h.next_five 2⟩
  have k := fifth_weight z l e (h.inj.ne (by decide))
  rw [edge_rows,every_hole z] at k
  have t : (holes R x).filter (flank (asGraph z.simple) x (p 2) (p 1) (p 3)) =
      (holes R x).filter (fun f => f (p 1) = f (p 3)) := by
    ext f
    rw [Finset.mem_filter,Finset.mem_filter]
    refine ⟨fun d => ⟨d.1,d.2.2⟩,fun d => ⟨d.1,?_,d.2⟩⟩
    exact h.spot_only (a:=x) (b:=x) z
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨d.1,rfl⟩,d.2⟩)
  rw [t] at k
  have d : pentExit (omitAt R x) p = 0 :=
    le_antisymm (le_of_not_gt (mt (h.exit_total z.simple).mpr z.failure))
      (Finset.sum_nonneg (fun i _ => pair_bound _ _ i))
  have z₀ := (h.as_cap z).sealed d
  have w : ringShift p 0 = p := funext fun i => congrArg p (zero_add i)
  rw [k,Nat.cast_mul,Nat.cast_ofNat,five_scale z₀.rename z₀.full,labelsOn,w,← mul_assoc]
  rw [show (5:ℤ)*24=120 by decide]
  unfold weightAt holdRim holes
  congr 4

end Frontier

end Xinghan.Plane
