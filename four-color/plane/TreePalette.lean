import TreeStripes

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

variable {L M N A B C : Shape} {I J K H : Prop}

variable {X Y Z P Q n i j a₁ a₂ : ℕ} {S W : List ℕ}
variable {E F : List (ℕ × ℕ)} {e f : ℕ × ℕ} {D : ℕ → Bool}

variable {d h : Fin n → Bool} {k : ℕ → Bool} {i₁ j₁ : Bool}

variable {p' q' x' y' : Hue}

def shade (e : Hue ≃ Hue) (x y : Hue) : Hue ≃ Hue :=
  e.trans (Equiv.swap (e x) y)

lemma shade_new (e : Hue ≃ Hue) (x y : Hue) : shade e x y x = y :=
  Equiv.swap_apply_left _ _

lemma shade_old {e : Hue ≃ Hue} (h : e p = q) (d : p = x ↔ q = y) : shade e x y p = q := by
  by_cases k : p = x
  · rw [k,d.mp k,shade_new]
  exact (Equiv.swap_apply_of_ne_of_ne (fun z => k (e.injective z))
    (fun z => k (d.mpr (h.symm.trans z)))).trans h

def same (p q x y p' q' x' y' : Hue) :=
  (p = q ↔ p' = q') ∧ (p = x ↔ p' = x') ∧ (q = x ↔ q' = x') ∧
  (p = y ↔ p' = y') ∧ (q = y ↔ q' = y') ∧ (x = y ↔ x' = y')

theorem four_labels (a : same p q x y p' q' x' y') :
    ∃ e : Hue ≃ Hue, e p = p' ∧ e q = q' ∧ e x = x' ∧ e y = y' := by
  obtain ⟨f,g,h,i,j,k⟩ := a
  let r := Equiv.refl Hue
  let s := shade r p p'
  let t := shade s q q'
  let u := shade t x x'
  have P : t p = p' := shade_old (shade_new r _ _) f
  have Q : t q = q' := shade_new s _ _
  exact ⟨shade u y y',shade_old (shade_old P g) i,shade_old (shade_old Q h) j,
    shade_old (shade_new t _ _) k,shade_new u _ _⟩

lemma strip_perm (e : Hue ≃ Hue) (a : Strip T x s y) :
    Strip T (e x) (s.map e) (e y) := by
  induction a with
  | base n => exact .base (e.injective.ne n)
  | split _ _ n i j =>
    rw [List.map_append,List.map_cons]
    exact .split i j (e.injective.ne n)

theorem move_meet (h : same p q x y p' q' x' y') (g : meet T U p q x y) :
    meet T U p' q' x' y' := by
  obtain ⟨e,i,j,k,l⟩ := four_labels h
  obtain ⟨s,t,u⟩ := g
  rw [←i,←j,←k,←l]
  exact ⟨_,strip_perm e t,strip_perm e u⟩

theorem meet_same (h : same p q x y p' q' x' y') :
    meet T U p q x y ↔ meet T U p' q' x' y' := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨move_meet ⟨a,b,c,d,e,f⟩,move_meet ⟨a.symm,b.symm,c.symm,d.symm,e.symm,f.symm⟩⟩

lemma exchange_meet : meet T U p q x y ↔ meet U T x y p q :=
  ⟨fun ⟨_,h,g⟩ => ⟨_,g,h⟩,fun ⟨_,g,h⟩ => ⟨_,h,g⟩⟩

end Canopy

end Xinghan.Plane
