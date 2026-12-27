import ThirteenCoverMass

/-! 同一张图中的每条边，在所有代表圈中的绝对净次数之和至多为二。 -/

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

theorem unit_bound (h : peripheral G s D) (x y : V) : (flow D x y).natAbs ≤ 1 := by
  have nd := distinct_of_map (k := Prod.fst) h.simple
  have o : Surgery.oriented D := fun _ _ => no_back h
  by_cases p : flow D x y = 0
  · simp [p]
  rcases net_mem p with m|m
  · rw [Core.nodup_positive nd o m]
    omega
  rw [flow_skew D x y,Core.nodup_positive nd o m]
  omega

theorem pick_three {α : Type} {f : α → Nat} {L : List α} (b : ∀ a ∈ L, f a ≤ 1)
    (h : 2 < mass L f) :
    ∃ a b c l, L.Perm (a::b::c::l) ∧ 0 < f a ∧ 0 < f b ∧ 0 < f c := by
  obtain ⟨a,A,p,t⟩ := mass_pick (show 0 < mass L f by omega)
  have v := b a (p.mem_iff.mpr List.mem_cons_self)
  rw [mass_perm p,mass_cons] at h
  obtain ⟨d,B,q,w⟩ := mass_pick (show 0 < mass A f by omega)
  have n := b d (p.mem_iff.mpr (List.mem_cons_of_mem _ (q.mem_iff.mpr List.mem_cons_self)))
  rw [mass_perm q,mass_cons] at h
  obtain ⟨c,l,r,u⟩ := mass_pick (show 0 < mass B f by omega)
  exact ⟨a,d,c,l,p.trans ((q.trans (r.cons d)).cons a),t,w,u⟩

theorem book.budget (b : book G s rows) (u : Supports G s) (pl : Planar G)
    (g : broad G s) (x y : V) :
    mass rows (fun D => (flow D x y).natAbs) ≤ 2 := by
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨D,E,F,l,t,p,q,r⟩ := pick_three (fun D m => unit_bound (b.ring _ m) x y) h
  have nd := (t.map along).nodup_iff.mp b.once
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at nd
  have v : ∀ A ∈ D::E::F::l, peripheral G s A := fun A m => b.ring A (t.mem_iff.mpr m)
  have k : ∀ A : List (Edge V), 0 < (flow A x y).natAbs → meeting A x y :=
    fun _ n => net_mem (fun e => by rw [e] at n; exact Nat.lt_irrefl _ n)
  exact at_most_two u pl g (v D (by simp)) (v E (by simp)) (v F (by simp))
    (k D p) (k E q) (k F r) nd.1.1 nd.1.2.1 nd.2.1.1

end Xinghan.Joint.Cover
