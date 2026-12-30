import RimProbePentPivot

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

def pentCode (e : Bool × Bool) : Fin 5 → Hue
  | 0 => q1
  | 1 => q0
  | 2 => q2
  | 3 => (false,e.1)
  | 4 => (true,e.2)

def pentBits := firstMap (pentCode (false,false))

lemma pentCode.good (e : Bool × Bool) : goodWord (pentCode e) := by
  intro i
  match i with
  | 0 => exact (by decide : q1 ≠ q0)
  | 1 => exact (by decide : q0 ≠ q2)
  | 2 => exact fun h => (by decide : true ≠ false) (congrArg Prod.fst h)
  | 3 => exact fun h => Bool.false_ne_true (congrArg Prod.fst h)
  | 4 => exact fun h => (by decide : true ≠ false) (congrArg Prod.fst h)

lemma pentCode.pinned (e : Bool × Bool) : pins pentBits 1 2 (pentCode e) := by
  refine ⟨?_,rfl,rfl⟩
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl

lemma pentCode.inj : Injective pentCode :=
  fun _ _ h => by
    have a := congrArg Prod.snd (congrFun h 3)
    have b := congrArg Prod.snd (congrFun h 4)
    exact Prod.ext a b

lemma pentCode.presents (a : goodWord a₀) (z : pins pentBits 1 2 a₀) :
    ∃ e, pentCode e = a₀ := by
  have bits (i) : (a₀ i).1 = pentBits i := congrFun z.1 i
  have b : (a₀ 0).2 = true := opposite_again (a 0).symm
    ((bits 1).trans (bits 0).symm) z.2.1
  use ((a₀ 3).2,(a₀ 4).2)
  funext i
  match i with
  | 0 => exact hue_ext (bits 0).symm b.symm
  | 1 => exact hue_ext (bits 1).symm z.2.1.symm
  | 2 => exact hue_ext (bits 2).symm z.2.2.symm
  | 3 => exact hue_ext (bits 3).symm rfl
  | 4 => exact hue_ext (bits 4).symm rfl

variable [Fintype V]

def pentCount (L : V → V → Prop) (p : Fin 5 → V) (e : Bool × Bool) :=
  weightAt p (validRows (allEdges L)) (pentCode e)

/-- Four families of extensions with the same first projection. -/
theorem pent_grid (h : FiveBand L p) (s : diskOrderOn (allEdges L) p) :
    pentCount L p (false,false) + pentCount L p (true,true) =
    pentCount L p (true,false) + pentCount L p (false,true) := by
  have u : Flexible (allEdges L) (validRows (allEdges L)) := by
    apply any_union
    intro b g m x
    rw [single_switch_eq]
    exact table_stable L _ m _ (.inl ⟨b,x,rfl⟩)
  have y : alt pentBits 1 2 3 4 := ⟨by decide,rfl,rfl⟩
  have z := grid_zero s u (by decide) (by decide) (by decide) y
    pentCode pentCode.inj pentCode.pinned
    (fun f a => pentCode.presents (h.good (rim_rows.mp a)))
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,product4,parity,
    pentCode, q0, q2, Bool.false_eq_true,ite_false,ite_true] at z
  unfold pentCount
  omega

end Frontier

end Xinghan.Plane
