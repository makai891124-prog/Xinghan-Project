import RimProbeTwoArcs

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}

def turn₆ {α : Type} (u : Fin 6 → α) (s i : Fin 6) := u (s+i)

theorem turn₆_twice {α : Type} (u : Fin 6 → α) (s r : Fin 6) :
    turn₆ (turn₆ u s) r = turn₆ u (s+r) := by
  funext i
  simp only [turn₆,add_assoc]

theorem turn₆_zero {α : Type} (u : Fin 6 → α) : turn₆ u 0 = u := by
  funext i
  rw [turn₆,zero_add]

/-- Boundary traces of a missing six-valent vertex, possibly restricted
    to a family closed under all the required two-colour exchanges. -/
structure Saturated (E : Finset (V × V)) (u : Fin 6 → V) (T : Tables V) : Prop where
  cyclic : ∀ s, diskOrderOn E (turn₆ u s)
  flex : Flexible E T
  around : ∀ f ∈ T, nearSix (f ∘ u)
  rename : ∀ σ : Hue ≃ Hue, ∀ f ∈ T, σ ∘ f ∈ T
  full : ∀ f ∈ T, Surjective (f ∘ u)

lemma Saturated.rename_eq (h : Saturated E u T) (σ : Hue ≃ Hue) (t : Six) :
    weightAt u T t = weightAt u T (σ ∘ t) := by
  rw [weight_sum,weight_sum]
  apply Finset.sum_nbij' (fun f => σ ∘ f) (fun f => σ.symm ∘ f)
    (h.rename σ) (h.rename σ.symm)
  · intro f _
    funext i
    exact σ.symm_apply_apply (f i)
  · intro f _
    funext i
    exact σ.apply_symm_apply (f i)
  intro f _
  have a : (σ ∘ f) ∘ u = σ ∘ t ↔ f ∘ u = t := by
    constructor
    · intro e
      exact funext (fun i => σ.injective (congrFun e i))
    · exact fun e => congrArg (σ ∘ ·) e
  split <;> split <;> first | rfl | tauto

lemma Saturated.relabel (h : Saturated E u T) {t s : Six} (σ : Hue ≃ Hue) (e : σ ∘ t = s) :
    weightAt u T t = weightAt u T s := (h.rename_eq σ t).trans (congrArg _ e)


lemma Saturated.disk (h : Saturated E u T) : diskOrderOn E u := by
  simpa only [turn₆_zero] using h.cyclic 0

lemma Saturated.absent (h : Saturated E u T) {t : Six} (y : Hue) (g : ∀ i, t i ≠ y) :
    weightAt u T t = 0 := by
  rw [weight_sum]
  apply Finset.sum_eq_zero
  intro f v
  obtain ⟨i,a⟩ := h.full f v y
  exact ite_eq_right (fun q : f ∘ u = t => g i ((congrFun q i).symm.trans a))

lemma Saturated.next (h : Saturated E u T) : Saturated E (turn₆ u 1) T := by
  refine ⟨fun s => by rw [turn₆_twice];exact h.cyclic _,h.flex,?_,h.rename,?_⟩
  · intro f v
    obtain ⟨a,b,c,d,e,k⟩ := h.around f v
    exact ⟨b,c,d,e,k,a⟩
  intro f v y
  obtain ⟨i,r⟩ := h.full f v y
  exact ⟨i-1,by change f (u (1+(i-1))) = y; rw [add_comm,sub_add_cancel];exact r⟩

lemma Saturated.rot (h : Saturated E u T) (s : Fin 6) : Saturated E (turn₆ u s) T := by
  match s with
  | 0 => rwa [turn₆_zero]
  | 1 => exact h.next
  | 2 => rw [← show (1:Fin 6)+1 = 2 from rfl,← turn₆_twice];exact h.next.next
  | 3 => simpa only [turn₆_twice,show (1:Fin 6)+1+1 = 3 from rfl] using h.next.next.next
  | 4 => simpa only [turn₆_twice,show (1:Fin 6)+1+1+1 = 4 from rfl] using h.next.next.next.next
  | 5 => simpa only [turn₆_twice,show (1:Fin 6)+1+1+1+1 = 5 from rfl] using h.next.next.next.next.next

lemma six_rotate_read (u : Fin 6 → V) (T : Tables V) (s : Fin 6) (t : Six) :
    weightAt (turn₆ u s) T (turn₆ t s) = weightAt u T t := by
  rw [weight_sum,weight_sum]
  apply Finset.sum_congr rfl
  intro f _
  have d : f ∘ turn₆ u s = turn₆ t s ↔ f ∘ u = t := by
    constructor
    · intro q
      funext i
      have e := congrFun q (i-s)
      simp only [comp_apply,turn₆,add_comm s _,sub_add_cancel] at e
      exact e
    intro q
    exact congrArg (turn₆ · s) q
  split <;> split <;> first | rfl | tauto

end Frontier

end Xinghan.Plane
