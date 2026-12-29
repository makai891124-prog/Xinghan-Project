import FifteenCutMix

/-!
整列交换的充要条件。点数要平衡，每列可通过，排除全是 B 和全是 D。这里移动的是点表，棱柱和封口始终固定。
-/
namespace Xinghan.Marked.Cut

open Wheel

theorem amount (w : Strip) (n : Nat) : (lots w n).length=n*w.length := by
  induction n with
  | zero => simp [lots]
  | succ n ih => rw [lots,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem batch (p : Letter) (n : Nat) : lots [p] n=List.replicate n p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lots,List.replicate_succ,ih];rfl

def uniform (s : Strip) (x : Letter) := ∀ p∈s, p=x

theorem pure {s : Strip} {p : Letter} {n : Nat} (h : s.Perm (lots [p] n)) :
    uniform s p := by
  rw [batch,List.perm_replicate] at h
  exact (List.eq_replicate_iff.mp h).2

theorem shuffled {s : Strip} (n : 3≤s.length) (k : admissible s)
    (z : shift s=0) (a : ¬ uniform s B) (m : ¬ uniform s D) : winning s := by
  have r := stocked k z
  suffices winning (expand s) by
    obtain ⟨v,t,l⟩ := this
    exact ⟨v,r.trans t,l⟩
  unfold expand at *
  by_cases o : 0<s.count C+s.count E+s.count F+s.count H
  · exact lifts _ _ _ _ _ _ _ o
  have c : s.count C=0 := by omega
  have e : s.count E=0 := by omega
  have f : s.count F=0 := by omega
  have h : s.count H=0 := by omega
  rw [c,e,f,h] at r ⊢
  apply light
  · have t := r.length_eq
    simp [stock,amount] at t
    omega
  · by_cases l : 0<s.count D+s.count G
    · exact l
    rw [show s.count D=0 by omega,show s.count G=0 by omega] at r
    exact (a (pure (n:=s.count B) (by simpa [stock,lots] using r))).elim
  by_cases l : 0<s.count B+s.count G
  · exact l
  rw [show s.count B=0 by omega,show s.count G=0 by omega] at r
  exact (m (pure (n:=s.count D) (by simpa [stock,lots] using r))).elim

theorem allowable {s : Strip} (u : solo s=1) : admissible s := by
  obtain ⟨i,l,v⟩ := bright_start u
  suffices ∀ (w : Strip) j k, flow w j=some k → admissible w from this _ _ _ v
  intro w
  induction w with
  | nil => simp [admissible]
  | cons x w ih =>
    obtain ⟨d,r⟩ := x
    intro j k t p m
    rw [flow] at t
    cases a : advance r (d+j) with
    | none => simp [a] at t
    | some y =>
      rcases List.mem_cons.mp m with rfl|m
      · obtain ⟨o,v,h⟩ := (rule ..).mp a
        unfold legal at h
        dsimp
        omega
      exact ih y k (by simpa [a] using t) p m

theorem doubling {s : Strip} (c : uniform s B ∨ uniform s D) : solo s≠1 := by
  have point (i : Nat) (r : Letter) (a : uniform s r)
      (p : flow [r] i=some i) : back s i=true := by
    have h : s=List.replicate s.length r := List.eq_replicate_iff.mpr ⟨rfl,a⟩
    rw [←batch] at h
    rw [back,h,routes p];simp
  rcases c with z|z
  · rw [solo,fixed,point 0 B z rfl,point 1 B z rfl]
    cases back s 2 <;> decide
  rw [solo,fixed,point 0 D z rfl,point 2 D z rfl]
  cases back s 1 <;> decide

theorem inventory {s : Strip} (n : 3≤s.length) :
    winning s ↔ admissible s ∧ shift s=0 ∧ ¬ uniform s B ∧ ¬ uniform s D := by
  constructor
  · rintro ⟨v,t,l⟩
    have z := must_balance l
    have k := allowable l
    refine ⟨fun _ e => k _ (t.subset e),?_,?_,?_⟩
    · rw [shift,(t.map Prod.fst).sum_nat,(t.map Prod.snd).sum_nat,t.length_eq]
      exact z
    · exact fun u => doubling (s:=v) (Or.inl (fun _ m => u _ (t.symm.subset m))) l
    exact fun u => doubling (s:=v) (Or.inr (fun _ m => u _ (t.symm.subset m))) l
  exact fun h => shuffled n h.1 h.2.1 h.2.2.1 h.2.2.2

end Xinghan.Marked.Cut
