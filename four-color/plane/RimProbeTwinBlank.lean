import RimProbeTwinBalance

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable [Fintype V]

theorem FullFan.twin_blank (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ l, JointAt p R x l (q l)) (s i j : Fin 5) (c d : Bool) :
    let U := twinPair (holes R x) p (afterJoint q) s i j c d
    ∀ f ∈ U, ∀ a, resetAt f x a ∈ U := by
  intro U f m a
  obtain ⟨t,b⟩ := Finset.mem_filter.mp m
  obtain ⟨l,e⟩ := Finset.mem_filter.mp t
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_filter.mpr
    refine ⟨rim_rows.mpr ?_,funext fun r => ?_⟩
    · intro u v w
      simpa only [resetAt,ite_eq_right w.1,ite_eq_right w.2.1] using (rim_rows.mp l) w
    have w : p (s+r) ≠ x := (z.simple.diff _ _ (h.spoke _)).symm
    change resetAt f x a (p (s+r)) = lockB r
    rw [resetAt,ite_eq_right w]
    exact congrFun e r
  have w (l) : afterJoint q l ≠ x := (k _).2
  simpa only [resetAt,ite_eq_right (w i),ite_eq_right (w j)] using b

theorem FullFan.twin_size (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ l, JointAt p R x l (q l)) (s i j : Fin 5) (c d : Bool) (a : Hue) :
    let U := twinPair (holes R x) p (afterJoint q) s i j c d
    8 * ((U.filter fun f => f x = a).card : ℤ) =
      if c = d then rootLevel R x p - jointGap R x p q i j else jointGap R x p q i j := by
  let U := twinPair (holes R x) p (afterJoint q) s i j c d
  have e := h.twin_blank z k s i j c d
  have t : U.card = 4 * (U.filter fun f => f x = a).card := by
    rw [free_slot_four e,free_slot_equal e q0 a]
  have b := h.joint_views z k
  have l := b.twin_balance i j c d
  rw [← b.twin s,t,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc] at l
  exact l

end Frontier

end Xinghan.Plane
