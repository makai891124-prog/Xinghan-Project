import RimProbeFreedom

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}

variable {R : V → V → Prop} {f g : V → Hue}
variable {a b c d : V} {x y : Hue}

variable [Fintype V]

theorem Patch.sector_count (z : Patch (allEdges R) u T) (pr : ∀ f ∈ T, Kempe.Proper R f)
     (h : Apart R (u 2) (u 5)) (d : Injective u) (x y : Hue) :
    windowCounts u T x y =
    ∑ f ∈ frozen u T, if allows R (u 2) f x ∧ allows R (u 5) f y then (1:ℤ) else 0 := by
  rw [windowCounts,weightAt,Finset.sum_boole]
  congr 1
  apply Finset.card_nbij' (shade (u 2) (u 5) q2 q2) (shade (u 2) (u 5) x y)
  · intro f m
    obtain ⟨v,w⟩ := raw_mem.mp m
    have p := pr _ v
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨f,v,rfl⟩,shade_read d w _ _⟩,
      permits_first p h (congrFun w 2),permits_last p h (congrFun w 5)⟩
  · intro f m
    obtain ⟨v,a,b⟩ := Finset.mem_filter.mp m
    have k := (Finset.mem_filter.mp v).2
    exact raw_mem.mpr ⟨z.complete pr h v a b,shade_read d k _ _⟩
  · intro f m
    have k := (raw_mem.mp m).2
    rw [shade_last]
    exact shade_restore (congrFun k 2) (congrFun k 5)
  · intro f m
    have k := (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).2
    rw [shade_last]
    exact shade_restore (congrFun k 2) (congrFun k 5)


theorem Patch.sector_apart (z : Patch (allEdges R) u T) (pr : ∀ f ∈ T, Kempe.Proper R f)
    (b : T.Nonempty) (d : Injective u) : Apart R (u 2) (u 5) := by
  obtain ⟨f,m,t⟩ := z.twin b
  have p : f (u 2) = f (u 5) := (congrFun t 2).trans (congrFun t 5).symm
  exact apart_of_same (d.ne (by decide : (2:Fin 6) ≠ 5)) (pr _ m) p

theorem Patch.sector_entries (z : Patch (allEdges R) u T) (pr : ∀ f ∈ T, Kempe.Proper R f)
    (b : T.Nonempty) (d : Injective u) :
    windowCounts u T = fun x y =>
      ∑ f ∈ frozen u T, entry (allows R (u 2) f x) * entry (allows R (u 5) f y) := by
  funext x y
  rw [z.sector_count pr (z.sector_apart pr b d) d x y]
  exact Finset.sum_congr rfl (fun _ _ => entry_prod _ _)

theorem Patch.sector_sum (z : Patch (allEdges R) u T) (pr : ∀ f ∈ T, Kempe.Proper R f)
    (b : T.Nonempty) (d : Injective u) :
    ∑ f ∈ frozen u T, bias R u f = -2 * scale u T := by
  rw [← z.signed_window,z.sector_entries pr b d]
  exact (signed_products (frozen u T) (allows R (u 2)) (allows R (u 5))).symm

theorem Patch.opposite (z : Patch (allEdges R) u T) (pr : ∀ f ∈ T, Kempe.Proper R f)
    (b : T.Nonempty) (d : Injective u) : ∃ f ∈ frozen u T, bias R u f < 0 := by
  have r := z.sector_sum pr b d
  have s := z.positive b
  by_contra k
  have x : 0 ≤ ∑ f ∈ frozen u T, bias R u f :=
    Finset.sum_nonneg fun f v => le_of_not_gt (fun g => k ⟨f,v,g⟩)
  omega

end Frontier

end Xinghan.Plane
