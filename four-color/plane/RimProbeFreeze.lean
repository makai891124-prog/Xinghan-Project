import RimProbeSites

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}

variable {R : V → V → Prop} {f g : V → Hue}
variable {a b c d : V} {x y : Hue}
variable {r s : Hue}

lemma shade_read (d : Injective u) (w : f ∘ u = window r s) (x y : Hue) :
    shade (u 2) (u 5) x y f ∘ u = window x y := by
  have unchanged (i : Fin 6) (a : i ≠ 2) (b : i ≠ 5) :
      shade (u 2) (u 5) x y f (u i) = window r s i :=
    (shade_else (d.ne a) (d.ne b)).trans (congrFun w i)
  exact six_ext (unchanged 0 (by decide) (by decide)) (unchanged 1 (by decide) (by decide))
    shade_first (unchanged 3 (by decide) (by decide)) (unchanged 4 (by decide) (by decide))
    (shade_second (d.ne (by decide : (2:Fin 6) ≠ 5)))

lemma unseat (p : Kempe.Proper R f) (a b : V) :
    intact R a b (shade a b q2 q2 f) := by
  intro i j e h k l m
  rw [shade_else e h,shade_else k l]
  exact p m

lemma permits_first (p : Kempe.Proper R f) (m : Apart R a b)
    (h : f a = x) : allows R a (shade a b q2 q2 f) x := by
  intro v e
  obtain ⟨k,l⟩ := m.clear e (.inl rfl)
  rw [shade_else k l,← h]
  exact proper_diff p e

lemma permits_last (p : Kempe.Proper R f) (m : Apart R a b)
    (h : f b = y) : allows R b (shade a b q2 q2 f) y := by
  intro v e
  obtain ⟨k,l⟩ := m.clear e (.inr rfl)
  rw [shade_else k l,← h]
  exact proper_diff p e

variable [Fintype V]

def rest (R : V → V → Prop) (u : Fin 6 → V) : Tables V := Finset.univ.filter
  (fun f => intact R (u 2) (u 5) f ∧ f ∘ u = window q2 q2)

lemma rest_mem : f ∈ rest R u ↔ intact R (u 2) (u 5) f ∧ f ∘ u = window q2 q2 :=
  ⟨fun m => (Finset.mem_filter.mp m).2,fun e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩

lemma raw_mem {α : Type} {P : α → Prop} {D : DecidablePred P} {S : Finset α} {a : α} :
    a ∈ @Finset.filter α P D S ↔ a ∈ S ∧ P a := by
  let _ := D
  exact Finset.mem_filter

lemma count_shades (h : Apart R (u 2) (u 5)) (d : Injective u) (x y : Hue) :
    windowCounts u (validRows (allEdges R)) x y =
    ∑ f ∈ rest R u, if allows R (u 2) f x ∧ allows R (u 5) f y then (1:ℤ) else 0 := by
  rw [windowCounts,weightAt,Finset.sum_boole]
  congr 1
  apply Finset.card_nbij' (shade (u 2) (u 5) q2 q2) (shade (u 2) (u 5) x y)
  · intro f m
    obtain ⟨v,w⟩ := raw_mem.mp m
    have p := rim_rows.mp v
    exact Finset.mem_filter.mpr ⟨rest_mem.mpr ⟨unseat p _ _,shade_read d w _ _⟩,
      permits_first p h (congrFun w 2),permits_last p h (congrFun w 5)⟩
  · intro f m
    obtain ⟨v,a,b⟩ := Finset.mem_filter.mp m
    obtain ⟨j,k⟩ := rest_mem.mp v
    exact raw_mem.mpr ⟨rim_rows.mpr (shade_proper h j a b),shade_read d k _ _⟩
  · intro f m
    have k := (raw_mem.mp m).2
    rw [shade_last]
    exact shade_restore (congrFun k 2) (congrFun k 5)
  · intro f m
    have k := (rest_mem.mp (Finset.mem_filter.mp m).1).2
    rw [shade_last]
    exact shade_restore (congrFun k 2) (congrFun k 5)

end Frontier

end Xinghan.Plane
