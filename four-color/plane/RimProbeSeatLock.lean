import RimProbeSeatFlow

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

theorem RimMarks.dark_face (h : RimMarks M R x p) (w : Pivots M R x g d)
    (u : omitAt R x a b) (v : omitAt R x b c) (l : omitAt R x c a) (n : ¬lit M a) :
    faceLine (seatFlow M g d) a b c = 0 := by
  have f := h.faces _ _ _ u v l
  have y := f.two n (h.space _ l.1)
  have z := f.flip.roll.roll.two n (h.space _ v.1)
  have r := f.root_turn n (w.centre b v.1 y) (w.centre c l.1 z)
    (w.gap _ u.1 n b (.inl u)) (w.gap _ u.1 n c (.inr l))
  simp only [faceLine,seatFlow,ite_eq_left y,ite_eq_left z,ite_eq_right n]
  omega

theorem RimMarks.zero (h : RimMarks M R x p) (w : Pivots M R x g d)
    (u : omitAt R x a b) (v : omitAt R x b c) (l : omitAt R x c a) :
    faceLine (seatFlow M g d) a b c = 0 := by
  by_cases i : lit M a
  · by_cases j : lit M b
    · by_cases k : lit M c
      · simp only [faceLine,seatFlow,ite_eq_left i,ite_eq_left j,ite_eq_left k]
        exact (h.faces _ _ _ u v l).turn (w.centre a u.1 i)
          (w.centre b v.1 j) (w.centre c l.1 k)
      have y := h.dark_face w l u v k
      unfold faceLine at *
      omega
    have y := h.dark_face w v l u j
    unfold faceLine at *
    omega
  exact h.dark_face w u v l i

def locked (M : V → Fin 5 → Prop) (R : V → V → Prop) (x a : V) :=
  a ≠ x ∧ ¬lit M a ∧ ∀ k, ¬starGap M R x a k

theorem RimMarks.unlocked (h : RimMarks M R x p)
    (l : ¬ ∃ a, locked M R x a) : ∃ g d, Pivots M R x g d := by
  apply h.pivots
  intro a i j
  by_contra! k
  exact l ⟨a,i,j,k⟩

theorem DiskSum.locked (u : DiskSum R x p) (h : RimMarks M R x p) :
    ∃ a, locked M R x a := by
  by_contra l
  obtain ⟨g,d,w⟩ := h.unlocked l
  have r := u.flow _ (seatFlow.skew M g d) (fun _ _ _ => h.zero w)
  simp only [h.rim_flow w] at r
  revert r
  decide

theorem FullFan.locked (u : FullFan R x p) (z : MaximalNet R S) (h : RimMarks M R x p) :
    ∃ a, locked M R x a := by
  by_contra l
  obtain ⟨g,d,w⟩ := h.unlocked l
  let W := fun a b => if a = x ∨ b = x then 0 else seatFlow M g d a b
  apply u.odd_line z (W:=W)
  · intro a b
    unfold W
    by_cases e : a = x ∨ b = x
    · simp [e,e.symm]
    simp only [ite_eq_right e,ite_eq_right (mt Or.symm e)]
    exact seatFlow.skew _ _ _ _ _
  · intro a b c i j k
    simp only [faceLine,W,ite_eq_right (not_or_intro i.1 j.1),
      ite_eq_right (not_or_intro j.1 k.1),ite_eq_right (not_or_intro k.1 i.1)]
    exact h.zero w i j k
  · intro i
    right
    simpa only [W,ite_eq_right (not_or_intro (h.present i) (h.present (i+1)))] using h.rim_flow w i
  intro a
  simp [W]
end Frontier

end Xinghan.Plane
