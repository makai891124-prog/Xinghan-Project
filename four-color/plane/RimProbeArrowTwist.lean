import RimProbeArrowWalk

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Relation Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b : V} {p q y : Fin 5 → V} {S : Finset V}
variable {F H B : ℕ → V → Hue} {n : ℕ} {β : Fin 5 → Bool}
variable {A : Time → V → Bool → Hue}
variable {u v w : SlotLit V} {i j : Time} {s d : Bool}

def joinFilms (F H : ℕ → V → Hue) (t : Time) (v : V) (s : Bool) :=
  if s then H t.val v else F t.val v

lemma Film.joined_lock (l : Film R x S p F) (r : Film R x S p H) :
    gridLock p (joinFilms F H) := by
  intro t i s
  have y : loopTick t.val = t := by apply Fin.ext; simp [loopTick]
  have a := l.lock t.val (Nat.le_of_lt t.isLt) i
  have b := r.lock t.val (Nat.le_of_lt t.isLt) i
  rw [y] at a b
  cases s
  · exact a
  exact b

theorem Film.twist (l : Film R x S p F) (r : Film R x S p H)
    (a : sameAway x (F 10) (H 0)) (b : sameAway x (H 10) (F 0)) :
    Coiled R x (joinFilms F H) := by
  constructor
  · intro t u v s w
    cases s
    · exact l.proper t.val (Nat.le_of_lt t.isLt) u v w
    exact r.proper t.val (Nat.le_of_lt t.isLt) u v w
  intro t v s u
  by_cases e : t = 9
  · subst t
    cases s
    · change tonePair (F 9 v) (H 0 v)
      rw [←a v u]
      exact l.time 9 (by decide) v u
    change tonePair (H 9 v) (F 0 v)
    rw [←b v u]
    exact r.time 9 (by decide) v u
  have v₀ : (t+1).val = t.val+1 := (by decide : ∀ t : Time, t ≠ 9 →
    (t+1).val = t.val+1) _ e
  simp only [joinFilms,advanceLit,ite_eq_right e,v₀]
  cases s
  · exact l.time _ t.isLt v u
  exact r.time _ t.isLt v u

def halfOrbit (R : V → V → Prop) (x : V) (A : Time → V → Bool → Hue) (u : SlotLit V) :=
  ∃ j : ℤ, ∃ m, ArrowWalk R x A u (flipLit u) (10 * (2*j + 1)) m ∧ 10 ≤ m

theorem Coiled.forces (h : Coiled R x A) (r : ReflTransGen (onGrid R x A) u (flipLit u)) :
    halfOrbit R x A u := by
  obtain ⟨k,m,w⟩ := h.lift_path r
  obtain ⟨⟨j,rfl⟩,t⟩ := w.odd
  exact ⟨j,m,w,t⟩

theorem Coiled.both_ways (h : Coiled R x A) (d : doubleBind (onGrid R x A) flipLit) :
    ∃ u, halfOrbit R x A u ∧ halfOrbit R x A (flipLit u) := by
  obtain ⟨u,w,a⟩ := d
  exact ⟨u,h.forces w,h.forces (by rw [flipLit.twice];exact a)⟩
end Frontier

end Xinghan.Plane
