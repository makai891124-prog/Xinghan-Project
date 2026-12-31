import RimProbeRiseFinish

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

variable {a d : D} {r : D → ℤ}


omit [Fintype D] in
lemma crestLoop.trim (p : crestLoop G (sendOne G f e) e) (u : UnitStream G f) :
    crestLoop G f e := by
  have r (d : D) (m : connect (crestStep G (sendOne G f e)) (G.edge e) d) :
      connect (crestStep G f) (G.edge e) d := by
    induction m with
    | refl => exact connect_refl _
    | @tail v w _ l ih =>
      rcases l with t|⟨t,rfl⟩
      · exact connect_trans ih (connect_of_rel (.inl t))
      by_cases a : v = e
      · rw [a]
      have y := u.le v
      rw [sendOne,ite_eq_right a] at t
      have c : f v = 1 := by split at t <;> omega
      exact connect_trans ih (connect_of_rel (.inr ⟨c,rfl⟩))
  exact r _ p

omit [Fintype D] in
lemma openPairFlow.crest (a : openPairFlow G f e) :
    crestLoop G (sendOne G f e) e ↔ crestLoop G f e := by
  refine ⟨fun p => p.trim a.unit,?_⟩
  have l (x : D) (y : f x = 1) : sendOne G f e x = 1 := by
    have n : x ≠ e := by intro t; rw [t,a.idle] at y; omega
    have k : x ≠ G.edge e := by intro t; rw [t,a.unit.anti,a.idle] at y; omega
    simp [sendOne,n,k,y]
  suffices ∀ d, connect (crestStep G f) (G.edge e) d →
      connect (crestStep G (sendOne G f e)) (G.edge e) d from this e
  intro d m
  induction m with
  | refl => exact connect_refl _
  | tail _ t ih =>
    apply connect_trans ih
    apply connect_of_rel
    rcases t with v|⟨v,rfl⟩
    · exact .inl v
    exact .inr ⟨l _ v,rfl⟩

end Frontier

end Xinghan.Plane
