import RimProbeWordsRing

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {n : ℕ} {a b c : Hue} {u : List Hue} {P S : List Hue → Prop}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin (n+3) → V}
variable {f : V → Hue} {K : Finset V}

variable [Fintype V]

theorem FullFan.ink_iff (h : FullFan R x p) (g : Neighbours R) :
    CanUse R Quad ↔ missingInk (fanWords R x p) := by
  constructor
  · intro t
    obtain ⟨f,w⟩ := palette_iff.mp t
    refine ⟨_,⟨f,rim_rows.mpr (fun _ _ r => w _ _ r.2.2),rfl⟩,f x,?_⟩
    intro m
    obtain ⟨i,e⟩ := List.mem_ofFn.mp m
    exact w _ _ (h.spoke i) e.symm
  rintro ⟨l,⟨f,a,rfl⟩,c,d⟩
  apply split_paint (c:=c) g _ (rim_rows.mp a)
  intro v e k
  obtain ⟨j,rfl⟩ := h.full _ e
  exact d (List.mem_ofFn.mpr ⟨j,k⟩)

/-- The single test that repeatedly removes an interval adjacent to
    the new interval recovers insertion of the deleted centre. -/
theorem FullFan.one_fan_test (h : FullFan R x p) (g : Neighbours R) :
    (∃ l, newInterval (fanWords R x p) l ∧ fanClose n l) ↔ CanUse R Quad :=
  (fan_close_iff (h.words_clean g)).trans (h.ink_iff g).symm

theorem FullFan.post_test (h : FullFan R x p) (g : Neighbours R)
    (e : earPass (n+3) (newInterval (fanWords R x p))) : CanUse R Quad :=
  (h.one_fan_test g).mp (e _ (fanClose.legal n))

omit [Fintype V] in
theorem all_lengths_fail (n : ℕ) (m : 5 ≤ n+3) :
    earPass (n+3) fourWords ∧ ¬earPass (n+3) (newInterval fourWords) ∧
      ¬missingInk fourWords :=
  ⟨four_pass m,four_fails_expansion n,by rintro ⟨l,b,c,w⟩;exact w (b.2 c)⟩
end Frontier

end Xinghan.Plane
