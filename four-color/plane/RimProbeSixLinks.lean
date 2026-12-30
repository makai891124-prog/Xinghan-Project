import RimProbeSixSum

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}
variable {R L : V → V → Prop} {x v w y : V} {S K : Finset V} {f : V → Hue}

lemma FullFan.next_six (h : FullFan R x u) (s : Fin 6) : R (u s) (u (s+1)) := by
  rcases (show ∀ i : Fin 6, i.val + 1 = (i+1).val ∨
      (i.val + 1 = 6 ∧ (i+1).val = 0) by decide) s with e|⟨a,b⟩
  · exact h.step e
  exact h.close a b

lemma FullFan.prev_six (h : FullFan R x u) (s : Fin 6) : R (u (s-1)) (u s) := by
  have e := h.next_six (s-1)
  rwa [sub_add_cancel] at e

lemma FullFan.rotate_six (h : FullFan R x u) (s : Fin 6) :
    FullFan R x (turn₆ u s) := by
  have e (i : Fin 6) : R (turn₆ u s i) (turn₆ u s (i+1)) := by
    rw [turn₆,turn₆,← add_assoc]
    exact h.next_six _
  refine ⟨⟨fun _ _ q => add_left_cancel (h.inj q),fun i => h.spoke (s+i),?_,?_⟩,?_⟩
  · intro i j d
    rw [← show i+1 = j from Fin.ext (by omega)]
    exact e _
  · intro i j a b
    rw [← show i+1 = j from Fin.ext (by omega)]
    exact e _
  intro v t
  obtain ⟨i,rfl⟩ := h.full _ t
  exact ⟨i-s,by rw [turn₆,add_comm,sub_add_cancel]⟩

lemma FullFan.close_six (h : FullFan R x u) (z : CriticalNet R S)
    (a : R x v) (b : R (u s) v) : v = u (s-1) ∨ v = u (s+1) :=
  resolve_mutual z (h.spoke s)
    ⟨h.spoke _,z.simple.back _ _ (h.prev_six s)⟩ ⟨h.spoke _,h.next_six s⟩
    (h.inj.ne ((show ∀ i : Fin 6, i-1 ≠ i+1 by decide) s)) ⟨a,b⟩

lemma FullFan.near_six (h : FullFan R x u) (hr : Neighbours R)
    (q : Kempe.Proper (omitAt R x) f) : nearSix (f ∘ u) := by
  have e (s : Fin 6) : f (u s) ≠ f (u (s+1)) :=
    q ⟨(hr.diff _ _ (h.spoke s)).symm,(hr.diff _ _ (h.spoke _)).symm,h.next_six _⟩
  exact ⟨e 0,e 1,e 2,e 3,e 4,e 5⟩

lemma FullFan.all_six (h : FullFan R x u) (z : CriticalNet R S)
    (q : Kempe.Proper (omitAt R x) f) : Surjective (f ∘ u) := by
  intro c
  by_contra no
  apply z.failure
  refine split_paint (c:=c) z.simple ?_ q
  intro v d r
  obtain ⟨i,rfl⟩ := h.full _ d
  exact no ⟨i,r⟩

end Frontier

end Xinghan.Plane
