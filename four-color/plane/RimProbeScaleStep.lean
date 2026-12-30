import RimProbeScaleBetween

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {U W : Fin 5 → Finset V} {i j : Fin 5} {A D : Finset V}

variable {M : V → Fin 5 → Prop} {u : Fin 6 → V}

lemma forkAt.step {k : Fin 5} (h : forkAt M a i) (l : forkAt M b k)
    (d : separateMarks M a b) : rimNext i k := by
  have r (t) : (t=i-1 ∨ t=i+1) → ¬(t=k-1 ∨ t=k+1) :=
    fun w z => d t ((h t).mpr w) ((l t).mpr z)
  exact (by unfold rimNext;decide : ∀ i k : Fin 5,
    (∀ t, (t=i-1 ∨ t=i+1) → ¬(t=k-1 ∨ t=k+1)) → rimNext i k) _ _ r

lemma rimNext.forward {s t r : Fin 5} (h : rimNext s t) (l : rimNext t r)
    (e : s ≠ r) : r-t = t-s :=
  (by unfold rimNext; decide : ∀ s t r, rimNext s t → rimNext t r → s ≠ r → r-t=t-s)
    _ _ _ h l e

theorem rimNext.path {v : Fin 5 → Fin 5} (d : Injective v)
    (h : rimNext (v 0) (v 1)) (l : rimNext (v 1) (v 2))
    (m : rimNext (v 2) (v 3)) (r : rimNext (v 3) (v 4)) : rimNext (v 4) (v 0) := by
  have i := h.forward l (d.ne (by decide))
  have j := l.forward m (d.ne (by decide))
  have k := m.forward r (d.ne (by decide))
  have f : v 4 - v 0 = 4 * (v 1 - v 0) := by
    rw [i] at j
    rw [j] at k
    calc
      _ = (v 4-v 3)+(v 3-v 2)+(v 2-v 1)+(v 1-v 0) := by rw [sub_add_sub_cancel,sub_add_sub_cancel,sub_add_sub_cancel]
      _ = _ := by rw [i,j,k];exact (by decide : ∀ a : Fin 5, a+a+a+a=4*a) _
  have s : ∀ a b c, rimNext a b → c-a = 4*(b-a) → rimNext c a := by
    unfold rimNext
    decide
  exact s _ _ _ h f

lemma rimNext.no_triangle {k : Fin 5} (h : rimNext i j) (l : rimNext j k) (r : rimNext k i) :
    False :=
  (by unfold rimNext;decide : ∀ i j k, rimNext i j → rimNext j k → ¬rimNext k i) _ _ _ h l r
end Frontier

end Xinghan.Plane
