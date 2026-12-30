import RimProbeCoastTotal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

variable {T : Tables V} {F G : ℕ → V → Hue}

def thinFrame (x : V) (B : ℕ → V → Hue) (n : ℕ) :=
  ∀ v w, movesOff x (B n) (B (n+10)) v → movesOff x (B n) (B (n+10)) w → v=w

def netTape (S : Finset V) (B : ℕ → V → Hue) (t : ℕ) (a : V) :=
  if a ∈ S then B t a else q0

lemma thinFrame.fixed (u : thinFrame x B n) (h : movesOff x (B n) (B (n+10)) a)
    (e : v ≠ x) (t : a ≠ v) : B n v = B (n+10) v :=
  by_contra fun l => t (u _ _ h ⟨e,l⟩)

lemma netTape.moved (u : movesOff x (netTape S B n) (netTape S B (n+10)) a) :
    a ∈ recolouredSet S x (B n) (B (n+10)) := by
  by_cases t : a ∈ S
  · exact recolouredSet.mem.mpr ⟨u.1,t,by simpa only [netTape,ite_eq_left t] using u.2⟩
  exact (u.2 (by simp [netTape,t])).elim

lemma netTape.thin (u : (recolouredSet S x (B n) (B (n+10))).card ≤ 1) :
    thinFrame x (netTape S B) n :=
  fun v w a b => Finset.card_le_one.mp u v (netTape.moved a) w (netTape.moved b)

variable [Fintype V]

theorem FullFan.clamp
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (d : dialRun (holes R x) p (afterJoint q) x β B) :
    dialRun (holes R x) p (afterJoint q) x β (netTape S B) := by
  intro t
  obtain ⟨m,l,u⟩ := orbit_mem.mp (d t).1
  refine ⟨orbit_mem.mpr ⟨rim_rows.mpr ?_,?_,?_⟩,?_⟩
  · intro v w e
    obtain ⟨a,b⟩ := z.names _ _ e.2.2
    simpa only [netTape,ite_eq_left a,ite_eq_left b] using rim_rows.mp m e
  · intro i
    have r := (z.names _ _ (h.spoke (tickAt (loopTick t)+i))).2
    simpa only [netTape,ite_eq_left r] using l i
  · intro i
    have r : afterJoint q (tickAt (loopTick t)+i) ∈ S := (z.names _ _ (k _).1.2).2
    simpa only [netTape,ite_eq_left r] using u i
  intro v n
  by_cases r : v ∈ S
  · simpa only [netTape,ite_eq_left r] using (d t).2 v n
  simp only [netTape,ite_eq_right r]
  decide
end Frontier

end Xinghan.Plane
