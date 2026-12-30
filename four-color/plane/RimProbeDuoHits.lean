import RimProbeDuoVolume

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {U W : Fin 5 → Finset V} {i j : Fin 5} {A D : Finset V}

def nearSet (S : Finset V) (x a : V) (B : ℕ → V → Hue) (i : Fin 5) :=
  let f := B (2*i.val+3)
  let g := B (2*i.val+3+10)
  if f a = q2 then lostTwo (S.erase x) f g else lostTwo (S.erase x) g f

def farSet (S : Finset V) (x a : V) (B : ℕ → V → Hue) (i : Fin 5) :=
  let f := B (2*i.val+3)
  let g := B (2*i.val+3+10)
  if f a = q2 then lostTwo (S.erase x) g f else lostTwo (S.erase x) f g

lemma nearSet.hit (t : rotorAt B a) (u : a ∈ S) (l : a ≠ x) (i : Fin 5) :
    a ∈ nearSet S x a B i := by
  have h := t.odd_ten i.val
  simp only [nearSet,lostTwo]
  split <;> exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨l,u⟩,by tauto⟩

lemma farSet.hit {M : V → Fin 5 → Prop}
    (t : EvenTape R x p M B) (z : CriticalNet R S) (f : fullFork M R x a)
    (l : R a b) (e : b ≠ x) (w : hitsAgain B i.val b) :
    b ∈ farSet S x a B i := by
  have u := Finset.mem_erase.mpr ⟨e,(z.names _ _ l).2⟩
  have m := t.proper (2*i.val+3) a b ⟨f.1,e,l⟩
  have v := t.proper (2*i.val+3+10) a b ⟨f.1,e,l⟩
  have r := (t.rotor f).odd_ten i.val
  unfold hitsAgain at w
  simp only [farSet,lostTwo]
  split <;> exact Finset.mem_filter.mpr ⟨u,by grind⟩

lemma EvenTape.all_five_again {M : V → Fin 5 → Prop}
    (t : EvenTape R x p M B) (f : fullFork M R x a)
    (l : R a b) (e : b ≠ x) : ∃ i : Fin 5, hitsAgain B i.val b := by
  have j : omitAt R x a b ∨ omitAt R x b a := .inl ⟨f.1,e,l⟩
  obtain ⟨m,y⟩ := t.neighbours_move f j
  refine ⟨halfHour m,?_⟩
  rw [t.next_to f j,halfHour.succ,halfHour.of_val]
  rwa [t.next_to f j,halfHour.succ] at y
end Frontier

end Xinghan.Plane
