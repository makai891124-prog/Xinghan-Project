import RimProbeGapLast

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

open Relation
variable {F H : ℕ → V → Hue} {i j : ℕ} {u : ℕ × V}

theorem Film.gap
    (l : Film R x S p F) (r : Film R x S p H)
    (j : ∀ a ∈ S.erase x, F 10 a = H 0 a)
    (u : omitAt R x a b) (v : omitAt R x a c) (w : omitAt R x b c)
    (cut : ∀ i, i < 10 → ¬tonePair (H i a) (F (i+1) a))
    (avoid : ∀ i, 0 < i → i < 10 → H i a ≠ F i b ∧ H i a ≠ F i c)
    (y : F 1 b = H 1 b) (z : F 1 c = H 1 c) : False := by
  let P (i : ℕ) := slid F H i a
  let L (i : ℕ) := slid F H i b
  let M (i : ℕ) := slid F H i c
  let Q (i : ℕ) := vacantInk (P i) (L i) (M i)
  have g (i : ℕ) (e : i ≤ 10) (d f : V) (k : omitAt R x d f) :
      slid F H i d ≠ slid F H i f := by
    unfold slid
    split_ifs
    · exact r.proper 1 (by decide) _ _ k
    exact l.proper _ (by omega) _ _ k
  have s (i : ℕ) (e : i ≤ 10) : FourNames (P i) (L i) (M i) (Q i) :=
    vacantInk.complete (g _ e _ _ u) (g _ e _ _ v) (g _ e _ _ w)
  have eq (i : ℕ) (e : i < 9) : Q i = H (i+1) a := by
    apply (fourth_ink (s i (by omega)) _).mpr
    have d := avoid (i+1) (by omega) (by omega)
    have m := ((verticalStep.criterion (l.time _ (show i+1 < 10 by omega) _ u.1)).mpr
      (cut _ (by omega))).apart
    simp only [P,L,M,slid,ite_eq_right (show i ≠ 10 by omega)]
    exact fun t => t.elim m (fun f => f.elim d.1.symm d.2.symm)
  have a₁ {i : ℕ} := l.slid_time (i:=i) r j (Finset.mem_erase.mpr ⟨u.1,(r.cover _ _ u.2.2).1⟩)
  have b₁ {i : ℕ} := l.slid_time (i:=i) r j (Finset.mem_erase.mpr ⟨w.1,(r.cover _ _ w.2.2).1⟩)
  have c₁ {i : ℕ} := l.slid_time (i:=i) r j (Finset.mem_erase.mpr ⟨w.2.1,(r.cover _ _ w.2.2).2⟩)
  have swap : FourNames (P 10) (L 10) (M 10) (F 1 a) := by
    have u := fourth_swap (s 0 (by decide))
    rw [eq 0 (by decide)] at u
    simpa only [P,L,M,slid,ite_true,ite_eq_right (by decide : (0:ℕ) ≠ 10),y,z] using u
  apply Quartet.impossible (P := P) (Q := Q) (L := L) (M := M)
  refine ⟨s,fun _ h => a₁ h,fun _ h => b₁ h,fun _ h => c₁ h,(eq 0 (by decide)).symm,
    (fourth_ink (s 10 (by decide)) _).mpr ((fourth_ink swap _).mp rfl),y.symm,?_⟩
  intro i h
  rcases Nat.eq_or_lt_of_le (show i ≤ 9 by omega) with rfl|e
  · have db := fourth_move (s 9 (by decide)) swap (a₁ (by decide : 9 < 10))
      (b₁ (by decide : 9 < 10)) (c₁ (by decide : 9 < 10))
    have m : P 9 = H 0 a := j a (Finset.mem_erase.mpr ⟨u.1,(r.cover _ _ u.2.2).1⟩)
    rw [m]
    exact ((verticalStep.criterion db).mpr (cut 0 (by decide))).swap
  rw [eq _ e]
  simp only [P,slid,ite_eq_right (ne_of_lt h)]
  exact (verticalStep.criterion (l.time _ (by omega) a u.1)).mpr (cut _ (by omega))
end Frontier

end Xinghan.Plane
