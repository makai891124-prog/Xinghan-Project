import RimProbeSeatTurn

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

def shortVal (k i : Fin 5) : ℤ := 2*((i-k+2).val : ℤ)-4

def longVal (k i : Fin 5) : ℤ := 2*((i-k).val : ℤ)-5

def rootVal (M : V → Fin 5 → Prop) (g : V → Fin 5) (k : Fin 5) (a : V) : ℤ :=
  if M a (g a) then shortVal k (g a) else longVal k (g a)

lemma forkAt.off (h : forkAt M a i) (t : ¬forkAt M a k) : i ≠ k :=
  fun e => t (e ▸ h)

lemma solo.root (h : solo M a (g a)) : rootVal M g k a = shortVal k (g a) :=
  ite_eq_left h.here

lemma forkAt.root (h : forkAt M a (g a)) : rootVal M g k a = longVal k (g a) := by
  apply ite_eq_right
  rw [h]
  exact (by decide : ∀ i : Fin 5, ¬(i = i-1 ∨ i = i+1)) _

lemma faceMarks.one_fork (f : faceMarks M a b c) (n : ¬lit M a)
    (u : solo M b i) (v : solo M c j) : False := by
  have m (s) := (f.hit s).resolve_left (dark_miss n s)
  have y := m (i+1)
  have z := m (i+3)
  unfold meetsSlot at y z
  rw [u,u,v,v] at y z
  exact (by decide : ∀ i j : Fin 5,
    ((i+1=i ∨ i+1+1=i) ∨ (i+1=j ∨ i+1+1=j)) →
    ((i+3=i ∨ i+3+1=i) ∨ (i+3=j ∨ i+3+1=j)) → False) i j y z

lemma faceMarks.mixed (f : faceMarks M a b c) (n : ¬lit M a)
    (u : solo M b i) (v : forkAt M c j) : i = j+2 ∨ i = j-2 := by
  have e : i ≠ j := by
    rintro rfl
    have t := (by decide : ∀ i : Fin 5, i+2 ≠ i ∧ i+2+1 ≠ i) i
    exact v.miss (((f.hit _).resolve_left (dark_miss n _)).resolve_left (u.miss t.1 t.2))
  have m := f.bc i u.here
  rw [v] at m
  exact (by decide : ∀ i j : Fin 5, i ≠ j → ¬(i = j-1 ∨ i = j+1) → i = j+2 ∨ i = j-2) i j e m

lemma separateMarks.both (e : separateMarks M b c) (u : forkAt M b i)
    (v : forkAt M c j) : j = i+1 ∨ j = i-1 := by
  have a := e _ u.left
  have b := e _ u.right
  rw [v] at a b
  exact (by decide : ∀ i j : Fin 5,
    ¬(i-1 = j-1 ∨ i-1 = j+1) → ¬(i+1 = j-1 ∨ i+1 = j+1) →
    j = i+1 ∨ j = i-1) i j a b
end Frontier

end Xinghan.Plane
