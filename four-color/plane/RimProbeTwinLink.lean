import RimProbeTwinRecognise

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable [Fintype V]

variable {l r₀ : Hue}

omit [Fintype V] in
lemma link_blank (u : v ≠ x) : ¬ Link (omitAt R x) f l r₀ v x := by
  have o {w} (d : Link (omitAt R x) f l r₀ v w) : w ≠ x := by
    induction d with
    | start => exact u
    | step _ a _ _ =>
      rcases a with t|t
      · exact t.2.1
      exact t.1
  exact fun d => o d rfl

theorem FullFan.twin_link (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (m : (friends R S (p (i+1))).card = 6) (n : (holes R x).card < 2880)
    (u : f ∈ holes R x) (w : Two f l r₀ (p (i+1)))
    (a : l ≠ r₀) (b : v ≠ x) (d : Two f l r₀ v) :
    ∃ j, Link (omitAt R x) f l r₀ v (p j) := by
  by_contra j
  let U := Link (omitAt R x) f l r₀ v
  have t := component_closed (omitAt R x) f l r₀ v
  have e (k) : ¬ U (p k) := fun t => j ⟨k,t⟩
  have y (s) (g : R (p (i+1)) (afterJoint q s)) : ¬ U (afterJoint q s) := by
    intro r
    have o : p (i+1) ≠ x := (z.simple.diff _ _ (h.spoke _)).symm
    exact e _ (t.next r (.inr ⟨o,(k _).2,g⟩) w)
  have y₁ : R (p (i+1)) (afterJoint q i) := (k _).1.2
  have y₂ : R (p (i+1)) (afterJoint q (i+1)) := by
    have read := (k (i+1+1)).1.1
    rw [add_sub_cancel_right] at read
    exact read
  have eq := h.recognise z k m n u (rim_rows.mpr (swap_proper (rim_rows.mp u) t))
    (funext fun k => (paint_out (e k)).symm) (paint_out (link_blank b)).symm
    (paint_out (y _ y₁)).symm (paint_out (y _ y₂)).symm
  have c := congrFun eq v
  rw [paint_in (Walk.start d)] at c
  rcases d with r|r
  · exact a (by simpa [r,Kempe.flip] using c)
  simp [r,Kempe.flip,a.symm] at c

end Frontier

end Xinghan.Plane
