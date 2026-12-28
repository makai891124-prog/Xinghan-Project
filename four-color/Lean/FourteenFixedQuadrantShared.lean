import FourteenDoubleControlSelect

/-! 允许每一条共边使用完全不同的原点和方向。对整块区域只要求闭象限约束，放宽轴上的归属。 -/

namespace Xinghan.Joint.FixedQuadrant

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open DoubleControl (permit recover kept observe)
variable {X F I R : Type} {A B : X → Prop} {S : V → X → Prop}
  {p q : X} {f : V → Color} {H : F → X → R × R} {t₀ : R}

variable [LE R]

def side (t₀ : R) (b : Bool) (x : R) := if b then t₀ ≤ x else x ≤ t₀

def contains (t₀ : R) (H : F → X → R × R) (α : Color) (i : F) (p : X) :=
  side t₀ α.1 (H i p).1 ∧ side t₀ α.2 (H i p).2

def faithful (H : F → X → R × R) := ∀ i p q, H i p = H i q → p = q

def touch (A B : X → Prop) := ∃ p q, p ≠ q ∧ A p ∧ B p ∧ A q ∧ B q

def adjacent (S : V → X → Prop) (G : Graph V) :=
  ∀ x y, G.edge x y → touch (S x) (S y)

def grant (t₀ : R) (H : F → X → R × R) (A B : X → Prop) (α β : Color) :=
  ∃ i, permit (contains t₀ H α) A i ∧ permit (contains t₀ H β) B i

def split (t₀ : R) (H : F → X → R × R) (S : V → X → Prop)
    (G : Graph V) (f : V → Color) :=
  ∀ x y, G.edge x y → f x ≠ f y ∧ grant t₀ H (S x) (S y) (f x) (f y)

def parity (a : Color) := a.1 ^^ a.2

variable (anti : ∀ a b : R, a ≤ b → b ≤ a → a = b)

include anti in
theorem axis {a b : Bool} {v : R} (e : a ≠ b)
    (h : side t₀ a v) (k : side t₀ b v) : v = t₀ := by
  cases a <;> cases b <;> simp [side] at h k e
  · exact anti _ _ h k
  exact anti _ _ k h

include anti in
theorem center {i : F} (a : α.1 ≠ β.1) (b : α.2 ≠ β.2)
    (h : contains t₀ H α i p) (k : contains t₀ H β i p) :
    H i p = (t₀,t₀) :=
  Prod.ext (axis anti a h.1 k.1) (axis anti b h.2 k.2)

include anti in
theorem no_diagonal (e : faithful H) (t : touch A B) (k : grant t₀ H A B α β) :
    α.1 = β.1 ∨ α.2 = β.2 := by
  obtain ⟨p,q,u,a,b,c,d⟩ := t
  obtain ⟨i,f,g⟩ := k
  exact Classical.or_iff_not_imp_left.mpr fun v => Classical.byContradiction fun w =>
    u (e i p q ((center anti v w (f p a) (g p b)).trans
      (center anti v w (f q c) (g q d)).symm))

theorem opposite_bit (u : α ≠ β) (t : α.1 = β.1 ∨ α.2 = β.2) : parity α ≠ parity β := by
  obtain ⟨a,b⟩ := α
  obtain ⟨c,d⟩ := β
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [parity]

include anti in
theorem binary (e : faithful H) (m : adjacent S G) (k : split t₀ H S G f) :
    ∀ x y, G.edge x y → parity (f x) ≠ parity (f y) := by
  intro x y b
  have a := k _ _ b
  exact opposite_bit a.1 (no_diagonal anti e (m _ _ b) a.2)

include anti in
theorem triangle (e : faithful H) (m : adjacent S G)
    (a : G.edge x y) (b : G.edge y z) (c : G.edge z x) :
    ¬∃ f, split t₀ H S G f := by
  rintro ⟨f,k⟩
  have h := binary anti e m k
  have u := h _ _ a
  have v := h _ _ b
  have w := h _ _ c
  cases h₁ : parity (f x) <;> cases h₂ : parity (f y) <;> cases h₃ : parity (f z) <;> grind only

end Xinghan.Joint.FixedQuadrant
