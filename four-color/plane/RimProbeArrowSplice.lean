import RimProbeArrowRule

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

lemma Film.apart (l : Film R x S p F) (r : Film R x S p H) (s : arrowClose R x S F H D)
    (i : t ≤ 10) (j : omitAt R x a b) :
    spliceAt S F H D t a ≠ spliceAt S F H D t b := by
  have z := l.cover _ _ j.2.2
  have al := l.proper t i a b j
  have ar := r.proper t i a b j
  simp only [spliceAt,ite_eq_left z.1,ite_eq_left z.2]
  split_ifs with u v v
  · exact ar
  · intro e
    have w : F t a ≠ H t a := fun m => al (m.trans e)
    have y : F t b ≠ H t b := fun m => ar (e.trans m)
    exact s.safe ⟨i,Finset.mem_erase.mpr ⟨j.1,z.1⟩,w⟩
      ⟨i,Finset.mem_erase.mpr ⟨j.2.1,z.2⟩,y⟩ u v (.inl ⟨rfl,.inl j.2.2,e⟩)
  · intro e
    have w : F t a ≠ H t a := fun m => ar (m.symm.trans e)
    have y : F t b ≠ H t b := fun m => al (e.trans m.symm)
    exact s.safe ⟨i,Finset.mem_erase.mpr ⟨j.2.1,z.2⟩,y⟩
      ⟨i,Finset.mem_erase.mpr ⟨j.1,z.1⟩,w⟩ v u (.inl ⟨rfl,.inr j.2.2,e.symm⟩)
  exact al

lemma Film.next (l : Film R x S p F) (r : Film R x S p H) (s : arrowClose R x S F H D)
    (i : t < 10) (j : a ≠ x) :
    tonePair (spliceAt S F H D t a) (spliceAt S F H D (t+1) a) := by
  have al := l.time t i a j
  have ar := r.time t i a j
  by_cases k : a ∈ S
  · have m := Finset.mem_erase.mpr ⟨j,k⟩
    simp only [spliceAt,ite_eq_left k]
    split_ifs with u v v
    · exact ar
    · by_contra e
      have w : F t a ≠ H t a := fun z => e (z ▸ al)
      have y : F (t+1) a ≠ H (t+1) a := fun z => e (z.symm ▸ ar)
      exact s.safe (u:=(t,a)) (v:=(t+1,a)) ⟨Nat.le_of_lt i,m,w⟩ ⟨i,m,y⟩ u v (.inr ⟨rfl,.inl ⟨rfl,e⟩⟩)
    · by_contra e
      have w : F t a ≠ H t a := fun z => e (z.symm ▸ ar)
      have y : F (t+1) a ≠ H (t+1) a := fun z => e (z ▸ al)
      exact s.safe (u:=(t+1,a)) (v:=(t,a)) ⟨i,m,y⟩ ⟨Nat.le_of_lt i,m,w⟩ v u (.inr ⟨rfl,.inr ⟨rfl,e⟩⟩)
    exact al
  simp only [spliceAt,ite_eq_right k]
  unfold tonePair
  decide

theorem Film.splice (l : Film R x S p F) (r : Film R x S p H) (s : arrowClose R x S F H D) :
    Film R x S p (spliceAt S F H D) := by
  refine ⟨l.cover,l.rim,fun _ i _ _ j => l.apart r s i j,fun _ i _ j => l.next r s i j,?_⟩
  intro t i k
  have y : ringShift p (tickAt (loopTick t)) k ∈ S :=
    (Finset.mem_erase.mp (l.rim (tickAt (loopTick t)+k))).2
  simp only [spliceAt,ite_eq_left y,l.lock t i k,r.lock t i k,ite_self]
end Frontier

end Xinghan.Plane
