import RimProbeStarReturn

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

def holdRim (T : Tables V) (p : Fin 5 → V) (w : Fin 5 → Hue) :=
  T.filter (fun f => f ∘ p = w)

def rimSplit (T : Tables V) (p : Fin 5 → V) (w : Fin 5 → Hue) (v : V) (c : Hue) :=
  (holdRim T p w).filter (fun f => f v = c)

theorem SealedDisk.edge_bound (z : SealedDisk E p T) (a : bothEnds E p v) (c : Hue) :
    (rimSplit T p lockB v c).card ≤ (rimSplit T p lockB v (swapLast c)).card := by
  obtain ⟨F,t,k⟩ := z.edge_return
  apply Finset.card_le_card_of_injOn F _ (fun _ _ _ _ e => t e)
  intro f m
  obtain ⟨r,d⟩ := Finset.mem_filter.mp m
  obtain ⟨b,e⟩ := Finset.mem_filter.mp r
  obtain ⟨h,l,g⟩ := k f b e
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h,l⟩,(g v a).trans (congrArg _ d)⟩

theorem SealedDisk.edge_half (z : SealedDisk E p T) (a : bothEnds E p v) :
    (rimSplit T p lockB v q2).card = (rimSplit T p lockB v q3).card :=
  le_antisymm (z.edge_bound a q2) (z.edge_bound a q3)

theorem SealedDisk.twice (z : SealedDisk E p T) (a : bothEnds E p v)
    (d : ∀ f ∈ T, f (p 0) ≠ f v ∧ f (p 1) ≠ f v) :
    (holdRim T p lockB).card = 2 * (rimSplit T p lockB v q2).card := by
  have e : holdRim T p lockB = rimSplit T p lockB v q2 ∪ rimSplit T p lockB v q3 := by
    apply Finset.ext
    intro f
    rw [Finset.mem_union,rimSplit,rimSplit,Finset.mem_filter,Finset.mem_filter]
    refine ⟨fun r => ?_,fun h => h.elim And.left And.left⟩
    obtain ⟨m,t⟩ := Finset.mem_filter.mp r
    have h₀ : q1 ≠ f v := fun h => (d f m).1 ((congrFun t 0).trans h)
    have h₁ : q0 ≠ f v := fun h => (d f m).2 ((congrFun t 1).trans h)
    have y : f v = q2 ∨ f v = q3 :=
      (by decide : ∀ c : Hue, q1 ≠ c → q0 ≠ c → c = q2 ∨ c = q3) _ h₀ h₁
    exact y.elim (fun b => .inl ⟨r,b⟩) (fun b => .inr ⟨r,b⟩)
  have m : Disjoint (rimSplit T p lockB v q2) (rimSplit T p lockB v q3) := by
    intro S t k f d
    exfalso
    exact (by decide : q2 ≠ q3) (((Finset.mem_filter.mp (t d)).2).symm.trans
      (Finset.mem_filter.mp (k d)).2)
  rw [e,Finset.card_union_of_disjoint m,← z.edge_half a,two_mul]

end Frontier

end Xinghan.Plane
