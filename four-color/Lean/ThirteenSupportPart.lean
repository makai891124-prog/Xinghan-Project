import ThirteenSupportCarry

/-! 把可见点的连通性压到一个标记。任何沿可见同层边保持的标记，都由边界决定。 -/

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

def has (t : Face V) (i : V) := i = t.1 ∨ i = t.2.1 ∨ i = t.2.2

theorem ends_of_use (m : uses t x y) : has t x ∧ has t y := by
  obtain ⟨a,b,c⟩ := t
  simp only [uses,sides,List.mem_cons,Prod.mk.injEq,List.not_mem_nil] at m
  simp only [has]
  grind only

theorem use_of_ends (m : has t x) (n : has t y) (e : x ≠ y) : uses t x y := by
  obtain ⟨a,b,c⟩ := t
  simp only [has] at m n
  simp only [uses,sides,List.mem_cons,Prod.mk.injEq,List.not_mem_nil]
  grind only

theorem seen_of_part (m : t ∈ fs) (n : has t x) : Seen fs x := by
  obtain ⟨a,b,c⟩ := t
  have f : CyclicFace fs a b c := .inl m
  simp only [has] at n
  rcases n with rfl|rfl|rfl
  · exact ⟨_,_,f⟩
  · exact ⟨_,_,cyclic_next f⟩
  exact ⟨_,_,cyclic_next (cyclic_next f)⟩

theorem part_of_seen (m : Seen fs x) : ∃ t ∈ fs, has t x := by
  obtain ⟨a,b,p⟩ := m
  rcases p with r|r|r <;> exact ⟨_,r,by simp [has]⟩

theorem used_real (ok : ∀ t ∈ fs, realFace G t) (m : t ∈ fs) (n : uses t x y) :
    G.edge x y := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨l,r,h⟩ := ok _ m
  have := G.symm l
  have := G.symm r
  have := G.symm h
  simp only [uses,sides,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at n
  grind only

theorem all_reached (q : minimalFlow fs) (ok : ∀ t ∈ fs, realFace G t)
    (f : forest G (fun i => ¬A i))
    (bd : ∀ x y, A x → flow (fs.flatMap sides) x y ≠ 0 → K x)
    (step : ∀ x y, A x → A y → touches fs x y → K x → K y)
    (m : Seen fs a) (r : A a) : K a := by
  let D := fun t : Face V => ∃ i, has t i ∧ A i ∧ ¬K i
  have p : carry fs A D := by
    rintro t u ⟨i,g,h,n⟩ x y k w
    have z := (ends_of_use w).1
    have s : ¬K x := by
      intro j
      by_cases e : x = i
      · exact n (e ▸ j)
      exact n (step x i k h ⟨_,u,use_of_ends z g e⟩ j)
    exact ⟨Classical.byContradiction (fun v => s (bd _ _ k v)),
      fun _ _ e => ⟨x,(ends_of_use e).1,k,s⟩⟩
  obtain ⟨t,u,h⟩ := part_of_seen m
  exact Classical.byContradiction fun n => p.none q ok f t u ⟨a,h,r,n⟩
end Xinghan.Joint.Support
