import FifteenLatitudeDistance

/-!
每条连通的路线恰好改 k 处，反之费用至多 k 的所有成功改法都是这样。自然数索引在 k 以后的尾巴不影响任何标记。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

variable {h : 2≤n} {p q : Site n k → Bool}

theorem unit_change (c : Nat → Fin n) (r : Fin k) :
    edits (changed c) r=1 := by
  have e : edit (changed c) r = fun i => i == c r.val := by
    funext i
    by_cases z : i=c r.val <;> simp [edit,changed,base,z]
  rw [edits,e]
  change (List.finRange n).count (c r.val) = 1
  simp [(List.nodup_finRange _).count]

theorem unit_cost (n k : Nat) (c : Nat → Fin n) : cost (k:=k) (changed c) = k := by
  have z := (enough_per (edits (k:=k) (changed c)) (List.finRange k)
    (fun i => Nat.le_of_eq (unit_change c i).symm)).2.mpr (fun i _ => unit_change c i)
  rw [List.length_finRange] at z
  simp [cost,z,changed]

theorem only_one {L : Type} {l : List L} {f : L → Bool} (z : l.countP f=1)
    {i j : L} (a : i∈l) (b : j∈l) (e : f i=true) (d : f j=true) : i=j := by
  rw [List.countP_eq_length_filter] at z
  have x := List.mem_filter.mpr ⟨a,e⟩
  have y := List.mem_filter.mpr ⟨b,d⟩
  obtain ⟨k,t⟩ := List.length_eq_one_iff.mp z
  rw [t,List.mem_singleton] at x y
  exact x.trans y.symm

theorem unique_cell (z : edits p r=1) : ∃ j, ∀ i, p (.ring r i) = base r.val j i := by
  obtain ⟨j,m,d⟩ := (List.one_le_countP_iff.mp (show 1≤edits p r by omega))
  refine ⟨j,?_⟩
  intro i
  by_cases e : i=j
  · subst i
    rw [base,ite_eq_left rfl]
    exact Bool.eq_not_of_ne (of_decide_eq_true d)
  rw [base,ite_eq_right e]
  exact Classical.byContradiction fun t =>
    e (only_one (f:=edit p r) z (List.mem_finRange _) m (decide_eq_true t) d)

theorem minimum (o : n%2=1) (s : Safe h p q) (z : cost p ≤ k) :
    ∃ c : Nat → Fin n, Path c k ∧ p=changed c := by
  obtain ⟨u,d,t⟩ := full_cost o s z
  let c (l : Nat) : Fin n :=
    if e : l<k then Classical.choose (unique_cell (t ⟨l,e⟩)) else ⟨0,by omega⟩
  have eq : p=changed c := by
    funext a
    cases a with
    | north => exact u
    | south => exact d
    | ring r i =>
      simp only [changed,c,dite_eq_left r.isLt]
      exact Classical.choose_spec (unique_cell (t r)) i
  exact ⟨c,trail (q:=q) (h:=h) (by rwa [← eq]),eq⟩

end Xinghan.Marked.Latitude
