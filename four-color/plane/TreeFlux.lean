import TreeLayout

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

variable {L M N A B C : Shape} {I J K H : Prop}

variable {α : Type} {X Y Z P Q : α} {S W : List α} {E F : List (α × α)}

variable {D : α → Bool} {M : α → Prop} {R : α → α → Prop}

/-- A mark is constant on edges with equal first bits. -/
def stays (D : α → Bool) (M : α → Prop) (X Y : α) := D X = D Y → (M X ↔ M Y)

def level (D : α → Bool) (X : α) : ℤ := if D X then 1 else 0

def fee (D : α → Bool) (M : α → Prop) (X Y : α) : ℤ :=
  if M X ∧ M Y then level D Y - level D X else 0

lemma stays_rev (h : stays D M X Y) : stays D M Y X := fun t => (h t.symm).symm

lemma fee_rev (D : α → Bool) (M : α → Prop) (X Y : α) :
    fee D M X Y = -fee D M Y X := by
  by_cases a : M X <;> by_cases b : M Y <;> simp [fee,a,b]

/-- With two lanes, some pair of vertices of every triangle agree.
    A mark constant on that pair makes the oriented sum telescope. -/
lemma zero_triangle (a : stays D M X Z) (b : stays D M Z Y) (c : stays D M X Y) :
    fee D M X Z + fee D M Z Y = fee D M X Y := by
  by_cases h : D X = D Z
  · simp [fee,level,h,a h]
  by_cases g : D Z = D Y
  · simp [fee,level,g,b g]
  have t : D X = D Y := by
    cases u : D X <;> cases v : D Z <;> cases w : D Y <;> simp_all
  rw [fee_rev D M Z Y]
  simp [fee,level,t,c t]

def complete (E : List (α × α)) (R : α → α → Prop) : Prop := ∀ e ∈ E, R e.1 e.2

lemma complete_join : complete (E ++ F) R ↔ complete E R ∧ complete F R := by
  simp only [complete,List.mem_append,or_imp,forall_and]

lemma complete_split :
    complete ((X,Y) :: E ++ F) R ↔ R X Y ∧ complete E R ∧ complete F R := by
  simp only [complete,List.cons_append,List.mem_cons,List.mem_append,or_imp,forall_and,forall_eq]

lemma root_edge (h : Layout T X S Y E) (f : complete E R) : R X Y := by
  cases h with
  | edge => exact f (X,Y) (by simp)
  | fork => exact (complete_split.mp f).1

def flux (D : α → Bool) (M : α → Prop) (X : α) : List α → α → ℤ
  | [], Y => fee D M X Y
  | Z :: S, Y => fee D M X Z + flux D M Z S Y

lemma flux_join (D : α → Bool) (M : α → Prop) (X : α) (S : List α) (Z : α)
    (W : List α) (Y : α) :
    flux D M X (S ++ Z :: W) Y = flux D M X S Z + flux D M Z W Y := by
  induction S generalizing X with
  | nil => rfl
  | cons a s i => rw [List.cons_append,flux,flux,i,add_assoc]

theorem flux_layout (h : Layout T X S Y E) (f : complete E (stays D M)) :
    flux D M X S Y = fee D M X Y := by
  induction h with
  | edge => rfl
  | fork a b i j =>
    obtain ⟨r,l,t⟩ := complete_split.mp f
    rw [flux_join,i l,j t,zero_triangle (root_edge a l) (root_edge b t) r]

end Canopy

end Xinghan.Plane
