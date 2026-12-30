import RimProbeDecadeDrift

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

open Xinghan.Ten

lemma endSwitch.different (h : endSwitch B a b) (i : a ≠ x) (j : b ≠ x) :
    ¬fixedHue x (B 0) (B 10) q1 ∧ ¬fixedHue x (B 0) (B 10) q3 := by
  have w : q1 ≠ q3 := by decide
  have v : q1 ≠ q0 := by decide
  have u : q0 ≠ q3 := by decide
  have r (k) (v : fixedHue x (B 0) (B 10) k) := And.intro (v _ i) (v _ j)
  rcases h with ⟨l,t⟩|⟨l,t⟩
  · exact ⟨fun d => w (((d _ i).mpr t).symm.trans l),fun d => w (t.symm.trans ((d _ i).mp l))⟩
  unfold endsOn at *
  constructor <;> intro y <;> have := r _ y <;> grind

theorem DiskSum.no_two (u : DiskSum R x p) (h : Decade R x p M B) :
    ¬fixedHue x (B 0) (B 10) q1 ∧ ¬fixedHue x (B 0) (B 10) q3 := by
  obtain ⟨a,b,f,r,_,v⟩ := u.drift h
  exact v.different f.1 (r.elim (fun e => e.2.1) (fun e => e.1))

lemma ten_read (b : rests x B n) (i : ℕ) (l : i ≤ 5) (v : a ≠ x) :
    marksFrom B n a (halfHour i) ↔ fromTick B n (2*i) a = q2 := by
  rcases l.eq_or_lt with rfl|l
  · exact b a v
  simp only [marksFrom,halfHour,Nat.mod_eq_of_lt l,fromTick]

variable [Fintype V]

theorem dialRun.decade (b : dialRun (holes R x) p y x β B)
    (e : ∀ i, p i ≠ x) (u : rests x B n) :
    Decade R x (ringShift p (tickAt (loopTick n))) (marksFrom B n) (fromTick B n) where
  proper := fun _ _ _ _ t => rim_rows.mp (orbit_mem.mp (b _).1).1 t
  follows := fun r _ => (b (n+r)).2
  reads := fun i l _ t => ten_read u i l t
  rim := by
    intro i j
    unfold marksFrom ringShift
    rw [vertex_at (b _).1,doubled_hour]
    rw [show tickAt (loopTick n)+i-(tickAt (loopTick n)-j) = i+j by
      rw [sub_eq_add_neg (tickAt (loopTick n)) j,add_sub_add_left_eq_sub,sub_neg_eq_add]]
    exact (by decide : ∀ i j : Fin 5, lockB (i+j) = q2 ↔ j = 2-i) i j
  present := fun _ => e _

theorem FullFan.one_return (u : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (l : rests x B n) :
    ∃ a v, fullFork (marksFrom B n) R x a ∧ omitAt R x a v ∧
      forkAt (marksFrom B n) v 0 ∧ endSwitch (fromTick B n) a v := by
  have d := b.decade (no_apex_on_rim z.simple u.toApexRim) l
  obtain ⟨a,g⟩ := (u.rotate_five _).locked z d.marks
  obtain ⟨v,e,m,w⟩ := d.drift g.complete
  refine ⟨a,v,g.complete,?_,m,w⟩
  exact e.elim id (fun r => ⟨r.2.1,r.1,z.simple.back _ _ r.2.2⟩)
end Frontier

end Xinghan.Plane
