import ThirteenCollapseMap

/-! 任意多片两两不交的连通区域可同时收缩。每片只指定一次根，所有边和路共用同一个投影。 -/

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

def apart (a b : V × (V → Prop)) := disjoint a.2 b.2

structure packed (L : List (V × (V → Prop))) (π : V → V) : Prop where
  in_set : ∀ t ∈ L, ∀ i, t.2 i → π i = t.1
  outside : ∀ i, (∀ t ∈ L, ¬t.2 i) → π i = i

theorem pack (u : Supports G s)
    (h : ∀ a ∈ L₀, rooted G a.2 a.1) (d : L₀.Pairwise apart) :
    ∃ H π, Minor G H ∧ carries G H π ∧ packed L₀ π := by
  induction L₀ generalizing G with
  | nil => exact ⟨G,id,selfMinor G,fun _ _ e _ => e,fun _ m => (List.not_mem_nil m).elim,fun _ _ => rfl⟩
  | cons t L ih =>
    obtain ⟨z,S⟩ := t
    obtain ⟨n,nd⟩ := List.pairwise_cons.mp d
    have f : rooted G S z := h _ List.mem_cons_self
    obtain ⟨H,p,l⟩ := shrink u f
    have a (t) (m : t ∈ L) := keep_rooted p (n t m) (h t (List.mem_cons_of_mem _ m))
    obtain ⟨I,ρ,b,g,r⟩ := ih l a nd
    refine ⟨_,_,p.minor.trans b,(projection p).trans g,?_,?_⟩
    · intro t w i m
      change ρ (merge S z i) = _
      rcases List.mem_cons.mp w with e|e
      · subst t
        rw [merge,ite_eq_left (show S i from m)]
        exact r.outside z (fun t k => n t k _ f.1)
      have e₁ : ¬S i := fun l => n t e _ l m
      rw [merge,ite_eq_right e₁]
      exact r.in_set t e i m
    intro i m
    change ρ (merge S z i) = i
    rw [merge,ite_eq_right (show ¬S i from m _ List.mem_cons_self)]
    exact r.outside i fun t k => m _ (List.mem_cons_of_mem _ k)

end Xinghan.Joint.Collapse
