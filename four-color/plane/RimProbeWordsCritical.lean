import RimProbeWordsSpot

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy
variable {n : ℕ} {a b c : Hue} {u : List Hue} {P S : List Hue → Prop}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin 5 → V}
variable {f : V → Hue} {K : Finset V} {w : Fin 5 → Hue} {s : Fin 5}

variable [Fintype V]

theorem FullFan.full_words (h : FullFan R x p) (z : CriticalNet R K)
    (l : List Hue) : fanWords R x p l ↔ l.length = 5 ∧ fourWords l := by
  constructor
  · intro a
    obtain ⟨r,t⟩ := h.words_clean z.simple l a
    obtain ⟨f,g,rfl⟩ := a
    exact ⟨r,t,fun c => List.mem_ofFn.mpr (h.rim_uses z g c)⟩
  rintro ⟨r,t,y⟩
  obtain ⟨w,rfl⟩ := five_list r
  have g := proper_list t
  have u : Surjective w := fun c => List.mem_ofFn.mp (y c)
  obtain ⟨s,b⟩ := some_spot g
  have d : ∀ i, spot w i ↔ i = s := only_spot g b (fourWords.one_spot u b)
    (fun a => fourWords.one_spot u a (by rwa [nxt_cycle]))
  have v := h.omission z.simple
  have m := h.first_positive z
  rw [← h.one_number z s 0] at m
  obtain ⟨f,p₁,j⟩ := (lone_weight v s).mpr m
  have W : agreeOn Finset.univ w (f ∘ p) :=
    fun i _ k _ => spots_complete g (v.good p₁) (fun i => (d i).trans (j i).symm) i k
  obtain ⟨σ,inj,q⟩ := W.align
  have e : w = (σ ∘ f) ∘ p := funext fun i => (q i (Finset.mem_univ _)).symm
  exact ⟨_,rim_rows.mpr (fun _ _ a => inj.ne (p₁ a)),congrArg List.ofFn e⟩

theorem FullFan.tests_before (h : FullFan R x p) (z : CriticalNet R K) :
    earPass 5 (fanWords R x p) := by
  intro P t
  obtain ⟨l,w,y⟩ := t.wide
  exact ⟨_,(h.full_words z _).mpr ⟨w.1,w.all le_rfl⟩,y⟩

theorem FullFan.tests_after (h : FullFan R x p) (z : CriticalNet R K) :
    ¬earPass 5 (newInterval (fanWords R x p)) :=
  fun e => z.failure (h.post_test z.simple e)
end Frontier

end Xinghan.Plane
