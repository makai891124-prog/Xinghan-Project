import RimProbeMarkAll

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

open Spin Canopy
variable {p : Fin 5 → V} {s r m : Fin 5} {Q : V → V → Prop}
variable {f g : V → Hue}

variable {a₀ b₀ : Fin 5 → Hue} {D : Fin 5 → Prop} {T : Tables V}
variable {p₁ p₂ : Fin 5 → V}

def uniqueAt (f : V → Hue) (p : Fin 5 → V) (s : Fin 5) :=
  ∀ i, s ≠ i → f (p s) ≠ f (p i)

/-- The apex x disappears, and uniqueness of the colour on the ring
    is exactly the price of identifying x with a boundary vertex. -/
theorem FullFan.merge_iff (hr : Neighbours R) (h : FullFan R x p) :
    Kempe.Proper (contractAt R x (p s)) f ↔
      Kempe.Proper (omitAt R x) f ∧ uniqueAt f p s := by
  constructor
  · intro a
    exact ⟨contraction_keeps hr a,fun i n => a ⟨h.inj.ne n,x,p i,h.spoke i,fuse_here _ _,
      ite_eq_right (hr.diff _ _ (h.spoke i)).symm⟩⟩
  rintro ⟨a,b⟩ _ _ ⟨n,i,j,e,rfl,rfl⟩
  have side (y) (d : R x y) (v : fuse x (p s) x ≠ fuse x (p s) y) :
      f (fuse x (p s) x) ≠ f (fuse x (p s) y) := by
    obtain ⟨k,rfl⟩ := h.full _ d
    rw [fuse_here,show fuse x (p s) (p k) = p k from
      ite_eq_right (hr.diff _ _ d).symm] at v ⊢
    exact b k (fun q => v (congrArg p q))
  by_cases m : i = x
  · subst i
    exact side j e n
  by_cases k : j = x
  · subst j
    exact (side i (hr.back _ _ e) n.symm).symm
  rw [show fuse x (p s) i = i from ite_eq_right m,
    show fuse x (p s) j = j from ite_eq_right k]
  exact a ⟨m,k,e⟩

def pivotAllowed (r s : Fin 5) := s ≠ nxt r ∧ s ≠ nxt (nxt (nxt r))

lemma at_mark_unique (eq : f ∘ ringShift p r = pentCode (false,true))
    (d : pivotAllowed r s) : uniqueAt f p s := by
  have v (i : Fin 5) : f (p (r+i)) = pentCode (false,true) i := congrFun eq i
  have a : ∀ k i : Fin 5, k ≠ 1 → k ≠ 3 → k ≠ i →
      pentCode (false,true) k ≠ pentCode (false,true) i := by decide
  intro i g
  obtain ⟨k,rfl⟩ : ∃ k, r+k = s := ⟨s-r,by abel⟩
  obtain ⟨j,rfl⟩ : ∃ j, r+j = i := ⟨i-r,by abel⟩
  rw [v,v]
  have u : nxt (nxt (nxt r)) = r+3 := by unfold nxt;rw [add_assoc,add_assoc];rfl
  apply a k j _ _ (fun e => g (congrArg (r+·) e))
  · rintro rfl
    exact d.1 rfl
  rintro rfl
  exact d.2 u.symm

end Frontier

end Xinghan.Plane
