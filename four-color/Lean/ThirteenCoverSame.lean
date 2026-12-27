import ThirteenCoverPath

/-! 同一顶点集的无弦圈，用任意一份有向记录检验即可。 -/

namespace Xinghan.Joint.Cover

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

open Xinghan.Joint.Meetings
open Xinghan.Joint.Crossing (skew)
open Xinghan.Flux (Integrates)
variable {rows : List (List (Edge V))}

theorem same_ring (p : skew W) (h : peripheral G s D) (l : peripheral G s E)
    (eq : along D = along E) (z : total D W = 0) : total E W = 0 := by
  obtain ⟨ψ,g⟩ := ring_potential h.closed.choose_spec h.simple z
  obtain ⟨a,w⟩ := l.closed
  let d := fun i j => ψ j - ψ i
  have k : total E W = total E d := by
    apply total_on
    intro i j m
    have t : along D i := eq.symm ▸ (at_source m : along E i)
    have u : along D j := eq.symm ▸ (arrived w m : along E j)
    rcases h.full _ _ t u (Eliminate.travel_uses w _ _ m) with n|n
    · exact g _ _ n
    unfold d
    rw [p i j,g _ _ n]
    omega
  have f : total E d = ψ a - ψ a := w.telescopes (ψ := ψ) (W := d) (fun _ _ _ => rfl)
  rw [k,f,Int.sub_self]

theorem finite_sets (s : List V) :
    ∃ t : List (V → Prop), ∀ S : V → Prop, (∀ i, S i → i ∈ s) → S ∈ t := by
  induction s with
  | nil =>
    refine ⟨[fun _ => False],?_⟩
    intro S h
    apply List.mem_singleton.mpr
    exact funext fun i => propext ⟨fun m => List.not_mem_nil (h i m),False.elim⟩
  | cons a s ih =>
    obtain ⟨t,h⟩ := ih
    let add := fun (S : V → Prop) i => i = a ∨ S i
    refine ⟨t ++ t.map add,?_⟩
    intro S k
    by_cases m : S a
    · apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨fun i => i ≠ a ∧ S i,h _ (fun i p => (List.mem_cons.mp (k _ p.2)).resolve_left p.1),?_⟩
      funext i
      apply propext
      unfold add
      by_cases e : i = a
      · subst i
        simp [m]
      simp [e]
    exact List.mem_append_left _ (h S fun i l =>
      (List.mem_cons.mp (k i l)).resolve_left fun e => m (e ▸ l))

end Xinghan.Joint.Cover
