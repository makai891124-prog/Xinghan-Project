import ThirteenSupportMinimal

/-! 只沿一层接触到的边传递。未覆盖的边全在另一层，闭流在那里也不可能非零。 -/

namespace Xinghan.Joint.Support

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface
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

variable {D₀ : Face V → Prop} {t r : Face V}

def touches (fs : List (Face V)) (a b : V) := ∃ t ∈ fs, uses t a b

theorem uses.swap (m : uses t x y) : uses t y x := Or.symm m

theorem nonzero_uses (p : flow (fs.flatMap sides) a b ≠ 0) : touches fs a b := by
  rcases net_mem p with h|h
  · obtain ⟨t,m,g⟩ := List.mem_flatMap.mp h
    exact ⟨t,m,.inl g⟩
  obtain ⟨t,m,g⟩ := List.mem_flatMap.mp h
  exact ⟨t,m,.inr g⟩

def carry (fs : List (Face V)) (A : V → Prop) (D : Face V → Prop) :=
  ∀ t ∈ fs, D t → ∀ x y, A x → uses t x y →
    flow (fs.flatMap sides) x y = 0 ∧ ∀ r ∈ fs, uses r x y → D r

theorem carry.no_boundary (h : carry fs A D₀) (m : A x) (y : V) :
    flow ((take fs D₀).flatMap sides) x y = 0 := by
  apply Classical.byContradiction
  intro p
  obtain ⟨t,g,f⟩ := nonzero_uses p
  obtain ⟨a,b⟩ := belongs.mp g
  obtain ⟨z,r⟩ := h _ a b x y m f
  have k : flow ((prune fs D₀).flatMap sides) x y = 0 :=
    vacuous fun _ v e => (in_prune.mp v).2 (r _ (in_prune.mp v).1 e)
  have := combined fs D₀ x y
  omega

theorem carry.none (q : minimalFlow fs) (ok : ∀ t ∈ fs, realFace G t)
    (f : forest G (fun i => ¬A i)) (h : carry fs A D₀) :
    ∀ t ∈ fs, ¬D₀ t := by
  apply q
  apply f.quiet
  intro i j m
  obtain ⟨t,r,s⟩ := nonzero_uses m
  have e : G.edge i j := by
    obtain ⟨k,x,y⟩ := t
    obtain ⟨a,b,d⟩ := ok _ (belongs.mp r).1
    have := G.symm a
    have := G.symm b
    have := G.symm d
    simp only [uses,sides,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at s
    grind only
  refine ⟨e,fun a => m (h.no_boundary a j),?_⟩
  intro b
  have := flow_skew ((take fs D₀).flatMap sides) i j
  have := h.no_boundary b i
  omega
end Xinghan.Joint.Support
