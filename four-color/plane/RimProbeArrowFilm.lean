import RimProbeArrowSplice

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

def openFilms (R : V → V → Prop) (x : V) (S : Finset V) (p : Fin 5 → V) : Prop :=
  ∀ F, Film R x S p F → (∀ a, a ≠ x → F 10 a = F 0 a) → False

theorem Film.close (l : Film R x S p F) (e : ∀ a, a ≠ x → F 10 a = F 0 a) :
    let C : Time → V → Hue := fun t => F t.val
    (∀ t a b, omitAt R x a b → C t a ≠ C t b) ∧
    (∀ t, C t ∘ ringShift p (tickAt t) = lockB) ∧
    (∀ t, pulse (C t) (C (t+1)) x) := by
  refine ⟨fun t => l.proper _ (Nat.le_of_lt t.isLt),?_,?_⟩
  · intro t
    have v : loopTick t.val = t := by apply Fin.ext; simp [loopTick]
    funext i
    have w := l.lock _ (Nat.le_of_lt t.isLt) i
    rw [v] at w
    exact w
  intro t v n
  change tonePair (F t.val v) (F (t+1).val v)
  by_cases r : t = 9
  · subst t
    change tonePair (F 9 v) (F 0 v)
    rw [← e _ n]
    exact l.time 9 (by decide) v n
  have y : (t+1).val = t.val+1 := (by decide : ∀ t : Time, t ≠ 9 →
    (t+1).val = t.val+1) _ r
  rw [y]
  exact l.time _ t.isLt _ n

theorem DiskSum.open_films (d : DiskSum R x p) (S : Finset V) : openFilms R x S p := by
  intro F l t
  obtain ⟨a,b,c⟩ := l.close t
  exact d.no_ten_loop (C:=fun t => F t.val) a b c

theorem FullFan.open_films [Fintype V] (h : FullFan R x p) (z : MaximalNet R S) :
    openFilms R x S p := by
  intro F l t
  obtain ⟨a,b,c⟩ := l.close t
  exact h.no_ten_loop z (A:=fun t => F t.val)
    (fun t => rim_rows.mpr fun _ _ e => a t _ _ e) b c
end Frontier

end Xinghan.Plane
