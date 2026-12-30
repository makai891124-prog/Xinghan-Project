import RimProbePetal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}
variable {w₀ : Fin 10 → V}
variable {p : Fin 5 → V}
variable {f : V → Hue} {r : Fin 5 → Hue} {m : Hue}

def petalsOK (t : Deca) (m : Hue) (r : Fin 5 → Hue) :=
  ∀ i, wedge m (t (evenIdx i)) (t (oddIdx i)) (t (evenIdx (i+1))) (r i) ∧
    r i ≠ r (i+1)

lemma five_ind {P : Fin 5 → Prop} (a : P 0) (b : P 1) (c : P 2)
    (d : P 3) (e : P 4) : ∀ i, P i := by
  intro i
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d
  | 4 => exact e

def five_vals {α : Type} (a b c d e : α) : Fin 5 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e

lemma fill_pattern {t : Deca} (v : FillTen t) : ∃ m r, petalsOK t m r := by
  obtain ⟨m,a,b,c,d,e,p,q,s,t₀,v,h,i,j,k,l⟩ := v
  refine ⟨m,five_vals a b c d e,?_⟩
  unfold petalsOK
  exact five_ind ⟨p,h⟩ ⟨q,i⟩ ⟨s,j⟩ ⟨t₀,k⟩ ⟨v,l⟩

def insertCore (f : V → Hue) (x : V) (p : Fin 5 → V) (m : Hue) (r : Fin 5 → Hue) (v : V) :=
  if v = x then m else if k : ∃ i, p i = v then r (Classical.choose k) else f v

lemma insert_x : insertCore f x p m r x = m := ite_eq_left rfl

lemma insert_p (z : Petals R x p w₀) (hr : Neighbours R) (i : Fin 5) :
    insertCore f x p m r (p i) = r i := by
  have h : ∃ j, p j = p i := ⟨i,rfl⟩
  rw [insertCore,ite_eq_right (hr.diff _ _ (z.radial i)).symm,dite_eq_left h,
    z.inside (Classical.choose_spec h)]

lemma insert_far (t : v ∉ petalSet x p) : insertCore f x p m r v = f v := by
  have h := not_or.mp (mt petal_mem.mpr t)
  rw [insertCore,ite_eq_right h.1,dite_eq_right h.2]

end Frontier

end Xinghan.Plane
