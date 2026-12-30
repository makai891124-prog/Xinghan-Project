import RimProbeTreeGrow

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}
variable {N m j : ℕ} {i : Fin 5}

variable {E : V → V → Prop} {F : V → Prop} {A D : Finset V}
variable {P : V × V → Prop}

def growsFrom (E : V → V → Prop) (U : Finset V) (a : V) :=
  ∀ A ⊆ U, a ∈ A → A.card < U.card → ∃ v ∈ A, ∃ w ∈ U, w ∉ A ∧ E v w

lemma growsFrom.build (r : ∀ a b, E a b → E b a) (s : a ∈ U) (e : growsFrom E U a)
    (n : ℕ) (v : n < U.card) :
    ∃ A ⊆ U, a ∈ A ∧ A.card = n+1 ∧ 2*n ≤ (netArcs E A).card := by
  induction n with
  | zero => exact ⟨{a},Finset.singleton_subset_iff.mpr s,Finset.mem_singleton_self _,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨A,k,t,d,l⟩ := ih (by omega)
    obtain ⟨b,y,c,u,h,f⟩ := e _ k t (by omega)
    have g := netArcs.grow r y h f
    refine ⟨insert c A,Finset.insert_subset u k,Finset.mem_insert_of_mem t,?_,by omega⟩
    rw [Finset.card_insert_of_notMem h,d]

theorem growsFrom.count (r : ∀ a b, E a b → E b a) (s : a ∈ U) (e : growsFrom E U a) :
    2*U.card ≤ (netArcs E U).card + 2 := by
  have y := Finset.card_pos.mpr (show U.Nonempty from ⟨a,s⟩)
  obtain ⟨A,k,_,_,t⟩ := e.build r s (U.card-1) (by omega)
  have i := Finset.card_le_card (netArcs.mono (E:=E) k)
  omega

lemma connected_growth (r : ∀ a b, E a b → E b a)
    (e : ∀ v, Walk E F a v ↔ v ∈ U) : growsFrom E U a := by
  intro A _ t l
  by_contra h
  have m (v : V) (s : Walk E F a v) : v ∈ A := by
    induction s with
    | start => exact t
    | @step y z p w n ih =>
      by_contra v
      exact h ⟨y,ih,z,(e z).mp (.step p w n),v,w.elim id (r _ _)⟩
  have i : U ⊆ A := fun v u => m _ ((e v).mpr u)
  exact Nat.not_lt_of_le (Finset.card_le_card i) l
end Frontier

end Xinghan.Plane
