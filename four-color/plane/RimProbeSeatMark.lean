import RimProbeJointSnag

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

def lit (M : V → Fin 5 → Prop) (a : V) := ∃ i, M a i

def solo (M : V → Fin 5 → Prop) (a : V) (i : Fin 5) :=
  ∀ j, M a j ↔ j = i

def forkAt (M : V → Fin 5 → Prop) (a : V) (i : Fin 5) :=
  ∀ j, M a j ↔ j = i-1 ∨ j = i+1

def markedAt (M : V → Fin 5 → Prop) (a : V) (i : Fin 5) :=
  solo M a i ∨ forkAt M a i

def spacedMarks (M : V → Fin 5 → Prop) (a : V) :=
  ∀ i, M a i → ¬M a (i+1)

lemma solo.here (h : solo M a i) : M a i := (h _).mpr rfl
lemma forkAt.left (h : forkAt M a i) : M a (i-1) := (h _).mpr (.inl rfl)
lemma forkAt.right (h : forkAt M a i) : M a (i+1) := (h _).mpr (.inr rfl)

lemma solo.where_marked (h : solo M a i) (s : markedAt M a j) : j = i := by
  rcases s with s|s
  · exact (h _).mp s.here
  have b := (h _).mp s.left
  have d := (h _).mp s.right
  exact ((by decide : ∀ j : Fin 5, j-1 ≠ j+1) j (b.trans d.symm)).elim

lemma spacedMarks.two (h : spacedMarks M a) (u : M a i) (w : M a j) :
    j = i ∨ j = i+2 ∨ j = i-2 := by
  apply (by decide : ∀ i j : Fin 5, j ≠ i+1 → i ≠ j+1 → j = i ∨ j = i+2 ∨ j = i-2) i j
  · exact fun e => h i u (e ▸ w)
  exact fun e => h j w (e ▸ u)

lemma spacedMarks.pair (h : spacedMarks M a) (u : M a i) (w : M a (i+2)) :
    forkAt M a (i+1) := by
  intro j
  rw [add_sub_cancel_right,show i+1+1 = i+2 by rw [add_assoc];rfl]
  refine ⟨fun r => ?_,fun s => s.elim (fun e => e.symm ▸ u) (fun e => e.symm ▸ w)⟩
  rcases h.two u r with t|t|t
  · exact .inl t
  · exact .inr t
  exfalso
  apply h (i+2) w
  rwa [(by decide : ∀ i : Fin 5, i+2+1=i-2) i,← t]

theorem spacedMarks.centre (h : spacedMarks M a) (w : lit M a) :
    ∃ i, markedAt M a i := by
  obtain ⟨i,u⟩ := w
  by_cases m : M a (i+2)
  · exact ⟨_,.inr (h.pair u m)⟩
  by_cases n : M a (i-2)
  · have q : M a (i-2+2) := by rwa [sub_add_cancel]
    exact ⟨_,.inr (h.pair n q)⟩
  refine ⟨i,.inl fun j => ⟨fun t => ?_,fun e => e.symm ▸ u⟩⟩
  rcases h.two u t with r|r|r
  · exact r
  · exact (m (r ▸ t)).elim
  exact (n (r ▸ t)).elim
end Frontier

end Xinghan.Plane
