import RimProbeSafeShrink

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
variable {a₁ b₁ c₁ d₁ : V}

structure FourArc (R : V → V → Prop) (v a b c d : V) : Prop where
  different : Injective (fourSlots a b c d)
  first : R v a
  second : R v b
  third : R v c
  last : R v d
  ab : R a b
  bc : R b c
  cd : R c d

def alternating (L : V → V → Prop) (a b c d : V) :=
  ∃ f : V → Hue, Kempe.Proper L f ∧ f a = f c ∧ f b = f d

lemma split_paint {c : Hue} (h : Neighbours R) (d : ∀ i, R x i → f i ≠ c)
    (k : Kempe.Proper (omitAt R x) f) : CanUse R Quad := by
  apply palette_iff.mpr
  refine ⟨fun i => if i = x then c else f i,fun i j e => ?_⟩
  dsimp only
  by_cases a : i = x
  · subst i
    have q := (h.diff _ _ e).symm
    rw [ite_eq_left rfl,ite_eq_right q]
    exact (d _ e).symm
  by_cases b : j = x
  · subst j
    rw [ite_eq_right a,ite_eq_left rfl]
    exact d _ (h.back _ _ e)
  rw [ite_eq_right a,ite_eq_right b]
  exact k ⟨a,b,e⟩

lemma contraction_keeps (hr : Neighbours R) (p : Kempe.Proper (contractAt R x v) f) :
    Kempe.Proper (omitAt R x) f :=
  fun _ _ e => p (fixed_edge hr (m:=fuse x v) (ite_eq_right e.1)
    (ite_eq_right e.2.1) e.2.2)

lemma fork_restore (hr : Neighbours R) (h : FullFan R x p)
    (t : alternating (contractAt R x (p 0)) (p 1) (p 2) (p 3) (p 4)) :
    CanUse R Quad := by
  obtain ⟨f,w,a,b⟩ := t
  obtain ⟨c,m,n,g⟩ := spare_of_three (f (p 0)) (f (p 1)) (f (p 2))
  refine split_paint (c:=c) hr ?_ (contraction_keeps hr w)
  intro i r
  obtain ⟨j,rfl⟩ := h.full i r
  match j with
  | 0 => exact m
  | 1 => exact n
  | 2 => exact g
  | 3 => exact a ▸ n
  | 4 => exact b ▸ g

end Frontier

end Xinghan.Plane
