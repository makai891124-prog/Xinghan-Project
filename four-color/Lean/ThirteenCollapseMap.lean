import ThirteenCollapseShrink

/-! 一条路经过同一块多次时，每次都使用同一个像点。两端像相同的步可以删除。 -/

namespace Xinghan.Joint.Collapse

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery

variable {π : V → V} {L₀ : List (V × (V → Prop))}

def carries (G H : Graph V) (π : V → V) :=
  ∀ i j, G.edge i j → π i ≠ π j → H.edge (π i) (π j)

theorem carries.trans (h : carries G H π) {L : Graph V} {ρ : V → V} (u : carries H L ρ) :
    carries G L (ρ ∘ π) :=
  fun _ _ e n => u _ _ (h _ _ e (fun f => n (congrArg ρ f))) n

theorem carries.walk (h : carries G H π) (p : Walk G.edge S a b)
    (k : ∀ i, S i → T (π i)) : Walk H.edge T (π a) (π b) := by
  induction p with
  | start m => exact .start (k _ m)
  | @step i j _ e g ih =>
    by_cases r : π i = π j
    · rwa [←r]
    exact ih.step (.inl (h _ _ (undirect e) r)) (k _ g)

noncomputable def merge (S : V → Prop) (x i : V) := if S i then x else i

theorem projection (p : Folded G H S x) : carries G H (merge S x) := by
  intro i j e n
  unfold merge at *
  by_cases u : S i <;> by_cases v : S j <;> simp only [u,v,ite_true,ite_false] at n ⊢
  · exact (n rfl).elim
  · exact p.front _ _ u v e
  · exact H.symm (p.front _ _ v u (G.symm e))
  exact p.outer _ _ u v e

def disjoint (S T : V → Prop) := ∀ i, S i → ¬T i

theorem disjoint.symm (h : disjoint S T) : disjoint T S :=
  fun i k f => h i f k

theorem keep_rooted (p : Folded G H S x) (k : disjoint S T) (h : rooted G T y) :
    rooted H T y := by
  refine ⟨h.1,?_⟩
  intro i w
  have f := (projection p).walk (T := T) (h.2 i w)
    fun j l => by rw [merge,ite_eq_right (k.symm _ l)]; exact l
  simpa only [merge,ite_eq_right (k.symm _ h.1),ite_eq_right (k.symm _ w)] using f

end Xinghan.Joint.Collapse
