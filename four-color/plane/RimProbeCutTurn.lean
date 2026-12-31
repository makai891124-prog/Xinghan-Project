import RimProbeCutNames

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

lemma singleError.carries_at {n : Neighbours R}
    (p : singleError (asGraph n) a b f) : carries (asGraph n) a b f := by
  constructor
  · rintro u v ⟨e,g,h⟩ t
    exact (p.2.2 u v e t).elim (fun w => g w.1) (fun w => h w.2)
  intro j u t
  exact (p.2.2 _ _ u (p.2.1.trans t.symm)).elim And.right
    (fun w => (n.diff _ _ p.1 w.1).elim)

lemma first_after_switch [DecidableEq Hue] (r s t : Hue) (p : r.1 = s.1) :
    (Equiv.swap r s t).1 = t.1 := by
  by_cases k : t = r
  · subst t
    rw [Equiv.swap_apply_left,p]
  by_cases g : t = s
  · subst t
    rw [Equiv.swap_apply_right,p]
  rw [Equiv.swap_apply_of_ne_of_ne k g]

theorem singleError.put (z : CriticalNet R S)
    (k : Shared (asGraph z.simple) a b c d) (l : c ≠ d)
    (p : singleError (asGraph z.simple) a b (shadeHue x y))
    (s : x a ≠ x c) (v : Bool) :
    ∃ w, singleError (asGraph z.simple) a b (shadeHue x w) ∧
      w a = y a ∧ w c = v ∧ w d = y d := by
  let f := shadeHue x y
  let r : Hue := (x c,v)
  have q : r ≠ f b := by
    rw [←show f a = f b from p.2.1]
    exact fun h => s (congrArg Prod.fst h.symm)
  let g := Xinghan.Plane.change R a f (f c) r c
  obtain ⟨u,t,bk,ct⟩ := side_values z k l (singleError.carries_at p) q
  have ba : g a = f b := (bk a).mpr p.2.1
  have bb : g b = f b := (bk b).mpr rfl
  have g₁ (j) : (g j).1 = x j := by
    unfold g Xinghan.Plane.change
    split
    · exact @first_after_switch (fun _ _ => Classical.propDecidable _) (f c) r (f j) rfl
    rfl
  refine ⟨fun i => (g i).2,?_,congrArg Prod.snd (ba.trans p.2.1.symm),
    congrArg Prod.snd u,congrArg Prod.snd t⟩
  have w : shadeHue x (fun i => (g i).2) = resetAt g a (g b) := by
    funext j
    change (x j,(g j).2) = _
    rw [←g₁]
    change g j = _
    unfold resetAt
    split
    next h => exact (congrArg g h).trans (ba.trans bb.symm)
    rfl
  rw [w]
  exact one_edge k.xi ct.1 ct.2
end Frontier

end Xinghan.Plane
