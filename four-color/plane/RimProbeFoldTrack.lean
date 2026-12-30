import RimProbeFoldTwice

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}

variable {m : ℕ}

lemma passesThree.pass (e : passesThree R x B n (n+10)) :
    passesEdge R x B (fromTick B 10) n ∧
    passesEdge R x B (fromTick B 10) (n+1) ∧
    passesEdge R x B (fromTick B 10) (n+2) := by
  obtain ⟨a,b,r,e,f,u,v,z,t⟩ := e
  have d (m : ℕ) (p : B (n+m) a = B (n+10+m) b) :
      passesEdge R x B (fromTick B 10) (n+m) := by
    refine ⟨b,a,r.2.1,r.1,.inr r.2.2,?_⟩
    unfold fromTick
    rw [show 10+(n+m)=n+10+m by omega,p]
  exact ⟨d 0 (e.trans f.symm),d 1 (u.trans v.symm),d 2 (z.trans t.symm)⟩

variable [Fintype V]

theorem FullFan.three_frames
 (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (N : ℕ) (g : recursTwenty x B) :
    ∃ i : Time, passesThree R x B (N+i.val) (N+i.val+10) := by
  obtain ⟨a,c,r,n,m,u,l,k⟩ := h.second_overlap z b
  have t : passesTwo R x B n m := ⟨a,c,r,l,k⟩
  obtain ⟨i,w⟩ := t.at_offset z.simple.back b.mark_run g u (N+1)
  refine ⟨i,b.mark_run.extend ?_⟩
  rwa [show N+i.val+1=N+1+i.val by omega,show N+i.val+10+1=N+1+i.val+10 by omega]

theorem FullFan.three_small
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ)
    (d : viewMass (holes R x) p (afterJoint q) β = 8) :
    ∃ i : Time, passesThree R x B (n+i.val) (n+i.val+10) :=
  h.three_frames z b n (h.twenty z k d b)
end Frontier

end Xinghan.Plane
