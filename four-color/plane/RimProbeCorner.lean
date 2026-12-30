import RimProbeDiamond

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}

variable {R : V → V → Prop} {f g : V → Hue}
variable {a b c d : V} {x y : Hue}

variable [Fintype V]

lemma actual_left (z : Hex R u) (m : f ∈ frozen u T)
    (p : pinnedTo (allows R (u 2) f) q0) : onlyHere R (u 2) f q2 := by
  have k : f (u 3) = q1 := congrFun (Finset.mem_filter.mp m).2 3
  have t : Kempe.Adj R (u 2) (u 3) := z.arc.edge ⟨by decide,by intro i e; omega⟩
  exact stuck p (fun h => h _ t k.symm)

lemma actual_right (z : Hex R u) (m : f ∈ frozen u T)
    (p : pinnedTo (allows R (u 5) f) q1) : onlyHere R (u 5) f q2 := by
  have k : f (u 0) = q0 := congrFun (Finset.mem_filter.mp m).2 0
  exact stuckRight p (fun h => h _ z.close k.symm)

omit [Fintype V] in
lemma pin_after (k : Apart R a b) (m : onlyHere R a f x) (s t : Hue) :
    onlyHere R a (shade a b s t f) x := by
  have u (w : Hue) : allows R a (shade a b s t f) w ↔ allows R a f w := by
    constructor <;> intro p i h <;>
      obtain ⟨l,r⟩ := k.clear h (.inl rfl) <;> simpa only [shade_else l r] using p _ h
  exact ⟨(u _).mpr m.1,fun _ e => m.2 _ ((u _).mp e)⟩

omit [Fintype V] in
lemma pin_before (k : Apart R a b) (m : onlyHere R b f y) (s t : Hue) :
    onlyHere R b (shade a b s t f) y := by
  have u (w : Hue) : allows R b (shade a b s t f) w ↔ allows R b f w := by
    constructor <;> intro p i h <;>
      obtain ⟨l,r⟩ := k.clear h (.inr rfl) <;> simpa only [shade_else l r] using p _ h
  exact ⟨(u _).mpr m.1,fun _ e => m.2 _ ((u _).mp e)⟩

theorem Patch.rigid_corner (h : Patch (allEdges R) u T) (z : Hex R u)
    (pr : ∀ f ∈ T, Kempe.Proper R f) (b : T.Nonempty) (d : Injective u) :
    ∃ f ∈ T, (onlyHere R (u 2) f q2 ∧ f (u 5) ≠ q2) ∨
      (onlyHere R (u 5) f q2 ∧ f (u 2) ≠ q2) := by
  obtain ⟨g,m,v⟩ := h.opposite pr b d
  have k := h.sector_apart pr b d
  rcases bad_factor v with ⟨p,t⟩|⟨t,p⟩
  · have r := actual_left z m p
    obtain ⟨y,a,c⟩ : ∃ y, allows R (u 5) g y ∧ y ≠ q2 := by
      rcases positive_lane t with w|w
      · exact ⟨q1,w,by decide⟩
      · exact ⟨q3,w,by decide⟩
    exact ⟨_,h.complete pr k m r.1 a,.inl ⟨pin_after k r _ _,by rw [shade_second k.diff];exact c⟩⟩
  · have r := actual_right z m p
    obtain ⟨x,a,c⟩ : ∃ x, allows R (u 2) g x ∧ x ≠ q2 := by
      rcases positive_lane t with w|w
      · exact ⟨q0,w,by decide⟩
      · exact ⟨q3,w,by decide⟩
    exact ⟨_,h.complete pr k m a r.1,.inr ⟨pin_before k r _ _,by rw [shade_first];exact c⟩⟩

end Frontier

end Xinghan.Plane
