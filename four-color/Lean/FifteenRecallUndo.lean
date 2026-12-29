import FifteenRecallAddress

/-!
盲撤回可退 0 至 r 步，无人提示被撤的字。对退到的任意一刻，都允许任意后续再测试复原。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}

def Through (n : Nat) : Nat → History → History → Prop
  | 0, w, v => Same n w v
  | r+1, w, v => Same n w v ∧ Through n r w.tail v.tail

theorem now (h : Through n r w v) : Same n w v := by
  cases r
  · exact h
  exact h.1

theorem branches (p : 0<n) (e : Same n w v) {x y : Bool} :
    Same n (x::w) (y::v) ↔ x=y := by
  rw [exact p]
  have k := (exact p).mp e
  change clock n ([x]++w)=clock n ([y]++v) ↔ x=y
  rw [clock_join,clock_join,k]
  refine ⟨fun t => ?_,fun a => by rw [a]⟩
  have q := congrArg Prod.snd t
  cases x <;> cases y <;> simp [plus,clock,sl,st] at q ⊢ <;> omega

theorem step_split (p : 0<n) (x y : Bool) :
    Through n (r+1) (x::w) (y::v) ↔ x=y ∧ Through n r w v := by
  rw [Through,List.tail_cons,List.tail_cons]
  exact and_congr_left (fun t => branches p (now t))

theorem asks : Through n r w v ↔
    ∀ i, i≤r → Same n (w.drop i) (v.drop i) := by
  induction r generalizing w v with
  | zero => simp [Through]
  | succ r ih =>
    rw [Through,ih]
    have eq (s : History) : s.tail=s.drop 1 := by cases s <;> rfl
    constructor
    · rintro ⟨a,b⟩ (_|i) hi
      · simpa
      simpa only [eq,List.drop_drop,Nat.add_comm] using b i (by omega)
    intro f
    refine ⟨by simpa using f 0 (by omega),fun i hi => ?_⟩
    simpa only [eq,List.drop_drop,Nat.add_comm] using f (i+1) (by omega)

end Xinghan.Marked.Recall
