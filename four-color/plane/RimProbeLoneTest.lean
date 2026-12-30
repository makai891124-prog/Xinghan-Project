import RimProbeLoneCut

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {F H : ℕ → V → Hue} {u v w : ℕ × V} {t m : ℕ}
variable {D : ℕ × V → Prop}

open Relation
variable {i j : ℕ}

lemma rotorAt.runs (r : rotorAt B a) (i : ℕ) :
    turnsDown (B (2+i) a) (B (2+(i+1)) a) := by
  have u := r (i/2)
  rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with h|h
  · rw [show 2+i=2*(i/2)+2 by omega,show 2+(i+1)=2*(i/2)+3 by omega]
    exact u.elim (fun t => .inr (.inr (.inr ⟨t.1,t.2.1⟩))) (fun t => .inr (.inl ⟨t.1,t.2.1⟩))
  rw [show 2+i=2*(i/2)+3 by omega,show 2+(i+1)=2*(i/2)+4 by omega]
  exact u.elim (fun t => .inl ⟨t.2.1,t.2.2⟩) (fun t => .inr (.inr (.inl ⟨t.2.1,t.2.2⟩)))

theorem stayPut.test (m : a ∈ S.erase x)
    (l : ∀ i, tonePair (B i a) (B (i+1) a)) (w : ∀ i, B (i+20) a = B i a) (n : ℕ) :
    ReflTransGen (stayPut R x S (fromTick B n) (fromTick B (n+10)) a) 0 10 ↔
      ∀ i, turnsDown (B (n+i) a) (B (n+(i+1)) a) := by
  have y (u i) : tonePair (fromTick B u i a) (fromTick B u (i+1) a) := l (u+i)
  rw [stayPut.iff_cut m (y n) (y (n+10))]
  exact verticalStep.rotation_iff (P:=fun i => fromTick B n i a)
    (Q:=fun i => fromTick B (n+10) i a) (y n)
    (fun i => by unfold fromTick; rw [show n+(i+10)=n+10+i by omega])
    (fun i => by unfold fromTick; rw [show n+10+(i+10)=n+i+20 by omega,w])

variable [Fintype V]

theorem FullFan.one_track (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) (m : a ∈ S.erase x) (n : ℕ) :
    ReflTransGen (stayPut R x S (fromTick B n) (fromTick B (n+10)) a) 0 10 ↔
      ∀ i, turnsDown (B (n+i) a) (B (n+(i+1)) a) :=
  stayPut.test m (fun i => (b i).2 _ (Finset.mem_erase.mp m).1)
    (fun i => h.twenty z k d b i _ (Finset.mem_erase.mp m).1) n
end Frontier

end Xinghan.Plane
