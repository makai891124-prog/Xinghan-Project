import RimProbeRiseReverse

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

theorem soloPaint.four_period (m : Neighbours R) (b : soloPaint R z x y)
    (p : connect (stepPaint R z priorHue) x y) :
    ∃ n : ℕ, 0 < n ∧ n % 4 = 0 ∧
      Relation.ReflTransGen (fun a d : S × ℕ =>
        stepPaint R z priorHue a.1 d.1 ∧ d.2 = a.2 + 1) (x,0) (y,n) := by
  have r {u : S} (q : connect (stepPaint R z priorHue) x u) :
      ∃ n : ℕ, (n = 0 → x = u) ∧ hueIndex (z u) = (hueIndex (z x) - n) % 4 ∧
        Relation.ReflTransGen (fun a d : S × ℕ =>
          stepPaint R z priorHue a.1 d.1 ∧ d.2 = a.2 + 1) (x,0) (u,n) := by
    induction q with
    | refl =>
      have h : ∀ w, hueIndex w = (hueIndex w - (0 : ℕ)) % 4 := by decide
      exact ⟨0,fun _ => rfl,h _,.refl⟩
    | @tail v w _ l ih =>
      obtain ⟨n,_,t,g⟩ := ih
      refine ⟨n+1,by omega,?_,.tail g ⟨l,rfl⟩⟩
      have h : ∀ w, hueIndex (priorHue w) = (hueIndex w - 1) % 4 := by decide
      rw [←l.2,h,t]
      omega
  obtain ⟨n,a,k,t⟩ := r p
  rw [←b.equal] at k
  have u : n ≠ 0 := fun r => m.diff _ _ b.link (congrArg Subtype.val (a r))
  exact ⟨n,by omega,by omega,t⟩

end Frontier

end Xinghan.Plane
