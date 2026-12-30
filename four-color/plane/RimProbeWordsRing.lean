import RimProbeWordsClose

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {n : ℕ} {a b c : Hue} {u : List Hue} {P S : List Hue → Prop}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin (n+3) → V}
variable {f : V → Hue} {K : Finset V}

theorem fan_close_iff (e : ∀ l, S l → l.length = n+3 ∧ cleanLoop l) :
    (∃ l, newInterval S l ∧ fanClose n l) ↔ missingInk S := by
  constructor
  · rintro ⟨l,⟨a,c,u,rfl,s,t,_⟩,g⟩
    exact ⟨_,s,c,fun d => (List.mem_cons.mp d).elim (Ne.symm t) (fanClose.avoid g)⟩
  rintro ⟨l,p,c,w⟩
  obtain ⟨k,t⟩ := e l p
  match l with
  | [] => simp at k
  | a::u =>
    obtain ⟨b,d⟩ := not_or.mp (mt List.mem_cons.mpr w)
    have z := cleanLoop.replace t d
    have y : u.length = n+2 := by simp at k; omega
    exact ⟨_,⟨a,c,u,rfl,p,Ne.symm b,z⟩,fanClose.of_avoid y z d⟩

lemma ring_clean {w : Fin (n+3) → Hue}
    (a : ∀ i j : Fin (n+3), i.val + 1 = j.val → w i ≠ w j)
    (b : ∀ i : Fin (n+3), i.val + 1 = n+3 → w i ≠ w 0) :
    cleanLoop (List.ofFn w) := by
  have h : List.IsChain (· ≠ ·) (List.ofFn w ++ [w 0]) := by
    apply List.isChain_iff_getElem.mpr
    intro i t
    simp only [List.length_append,List.length_ofFn,List.length_cons,List.length_nil] at t
    rw [List.getElem_append_left (by rw [List.length_ofFn];omega)]
    by_cases y : i + 1 < n+3
    · rw [List.getElem_append_left (by rw [List.length_ofFn];omega),List.getElem_ofFn,List.getElem_ofFn]
      exact a _ _ rfl
    rw [List.getElem_append_right (by rw [List.length_ofFn];omega),List.getElem_ofFn]
    simpa using b ⟨i,by omega⟩ (by dsimp;omega)
  rw [List.ofFn_succ] at h ⊢
  exact h

variable [Fintype V]

def fanWords (R : V → V → Prop) (x : V) {m : ℕ} (p : Fin m → V) (l : List Hue) :=
  ∃ f ∈ holes R x, l = List.ofFn (f ∘ p)

theorem FullFan.words_clean (h : FullFan R x p) (g : Neighbours R)
    (l : List Hue) (e : fanWords R x p l) : l.length = n+3 ∧ cleanLoop l := by
  obtain ⟨f,w,rfl⟩ := e
  have d := no_apex_on_rim g h.toApexRim
  refine ⟨List.length_ofFn,ring_clean ?_ ?_⟩
  · exact fun i j r => rim_rows.mp w ⟨d i,d j,h.step r⟩
  exact fun i r => rim_rows.mp w ⟨d i,d _,h.close r rfl⟩
end Frontier

end Xinghan.Plane
