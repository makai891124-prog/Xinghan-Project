import ThirteenTableCoreGraph

/-! 在有限团上对齐两份着色，每次对换一对颜色，已对齐的色不动。 -/

namespace Xinghan.Joint.TableCore

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}


open Xinghan.Kempe (Color flip flip_flip Link Two)
open Xinghan.Boundary (Proper Colorable)
variable {c c₀ c₁ : V → Color} {f : Shadow.Ink → Color} {a₀ b₀ : Color}

def faithful (c : V → Color) (J : V → Prop) :=
  ∀ x y, J x → J y → x ≠ y → c x ≠ c y

theorem align_part (u : faithful c J) (t : faithful c₀ J) (s : List V) :
    ∃ f : Color → Color, (∀ x y, f x = f y → x = y) ∧
      ∀ i ∈ s, J i → f (c i) = c₀ i := by
  induction s with
  | nil => exact ⟨id,fun _ _ h => h,fun i h => (List.not_mem_nil h).elim⟩
  | cons x s ih =>
    obtain ⟨f,g,e⟩ := ih
    by_cases l : J x
    · let F := flip (f (c x)) (c₀ x)
      have inv (i) : F (F i) = i := flip_flip _ _ _
      refine ⟨F ∘ f,fun i j eq => g i j ((inv _).symm.trans ((congrArg F eq).trans (inv _))),?_⟩
      intro i m h
      by_cases a : i = x
      · subst i
        simp [F,Kempe.flip]
      have n := fun b => u i x h l a (g _ _ b)
      have r := e i ((List.mem_cons.mp m).resolve_left a) h
      have z : f (c i) ≠ c₀ x := fun b => t i x h l a (r.symm.trans b)
      simp only [Function.comp_apply,F,Kempe.flip,ite_eq_right n,ite_eq_right z]
      exact r
    exact ⟨f,g,fun i m h => e i ((List.mem_cons.mp m).resolve_left
      (fun a => l (a ▸ h))) h⟩

end Xinghan.Joint.TableCore
