import RimProbePentSurvival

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

variable {z : Hue} {D : V → V → Prop}
variable {q : Fin 5 → V}

def chordCode (z : Hue) : Fin 5 → Hue
  | 0 => q1
  | 1 => q0
  | 2 => z
  | 3 => q0
  | 4 => q3

def pinEnds (p : Fin 5 → V) (f : V → Hue) :=
  f (p 0) = q1 ∧ f (p 1) = q0 ∧ f (p 3) = q0 ∧ f (p 4) = q3

lemma chordCode.iff_pin :
    f ∘ p = chordCode z ↔ pinEnds p f ∧ f (p 2) = z := by
  constructor
  · intro h
    exact ⟨⟨congrFun h 0,congrFun h 1,congrFun h 3,congrFun h 4⟩,congrFun h 2⟩
  rintro ⟨⟨a,b,c,d⟩,e⟩
  funext i
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact e
  | 3 => exact c
  | 4 => exact d

variable [Fintype V]

lemma first_chord (L : V → V → Prop) (p : Fin 5 → V) :
    readCount L p (chordCode q1) = pairMark L p 4 := by
  let σ := perm6 q2 q0 q3 q1 (palette q1 q3 q0 q2) ⟨rfl,rfl,rfl,rfl⟩
  have h : σ ∘ ringShift (chordCode q1) 4 = pentCode (false,false) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  rw [← read_shift L _ 4,read_relabel _ _ _ σ,h]
  rfl

lemma middle_chord (L : V → V → Prop) (p : Fin 5 → V) :
    readCount L p (chordCode q2) = oneMark L p 0 := by
  have d : chordCode q2 = pentCode (false,true) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  have u : ringShift p 0 = p := by funext j; exact congrArg p (zero_add j)
  rw [d,oneMark,u]
  rfl

lemma last_chord (L : V → V → Prop) (p : Fin 5 → V) :
    readCount L p (chordCode q3) = pairMark L p 0 := by
  let σ := perm6 q0 q1 q3 q2 (palette q0 q1 q3 q2) ⟨rfl,rfl,rfl,rfl⟩
  have h : σ ∘ chordCode q3 = pentCode (false,false) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
  have u : ringShift p 0 = p := by funext j; exact congrArg p (zero_add j)
  rw [read_relabel _ _ _ σ,h,pairMark,u]
  rfl

end Frontier

end Xinghan.Plane
