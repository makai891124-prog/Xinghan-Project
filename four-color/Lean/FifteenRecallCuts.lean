import FifteenRecallCancel

/-!
用户指定若干可退的存档点。按距离从最近一次存档向旧处排。各段使用自己的进位制。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}
variable {schedule : List Nat}

def Check (n : Nat) : List Nat → History → History → Prop
  | [],w,v => Same n w v
  | k::s,w,v => Same n w v ∧ Check n s (w.drop k) (v.drop k)

def cuts : List Nat → List Nat
  | [] => [0]
  | k::s => 0 :: (cuts s).map (k+·)

theorem looking (s : List Nat) :
    Check n s w v ↔ ∀ i ∈ cuts s, Same n (w.drop i) (v.drop i) := by
  induction s generalizing w v with
  | nil => simp [Check,cuts]
  | cons k s ih =>
    rw [Check,cuts,ih]
    simp only [List.forall_mem_cons,List.drop_zero,List.forall_mem_map,List.drop_drop]

theorem check_now (h : Check n schedule w v) : Same n w v := by
  cases schedule
  · exact h
  exact h.1

theorem split_check (p : 0<n) :
    Check n (k::schedule) w v ↔
      Same n (w.take k) (v.take k) ∧ Check n schedule (w.drop k) (v.drop k) := by
  rw [Check]
  refine and_congr_left (fun h => ?_)
  have e := separate (t:=w.take k) (u:=v.take k) p (check_now h)
  rwa [List.take_append_drop,List.take_append_drop] at e

def capacity (n k : Nat) : List Nat → Nat
  | [] => limit n k
  | l::s => capacity n k s * limit n l

def pack (n : Nat) : List Nat → History → Nat
  | [],w => small n w
  | l::s,w => small n (w.take l) + limit n l * pack n s (w.drop l)

def witness (n k : Nat) : List Nat → Nat → History
  | [],i => atTime k i
  | l::s,i => atTime l (i%limit n l) ++ witness n k s (i/limit n l)

theorem radix_pos (p : 0<n) (k : Nat) : 0<limit n k := by unfold limit; omega

theorem lengths (e : w.length=(l::schedule).sum+k) :
    (w.take l).length=l ∧ (w.drop l).length=schedule.sum+k := by
  simp only [List.sum_cons,List.length_take,List.length_drop] at *
  omega

theorem fits (p : 0<n) (e : w.length=k) : small n w<limit n k := e ▸ inside p w

theorem split_nat (ha : a<n) (hb : b<n) :
    a+n*i=b+n*j ↔ a=b ∧ i=j := by
  refine ⟨fun e => ?_,fun h => by rw [h.1,h.2]⟩
  have a' := congrArg (· % n) e
  have b' := congrArg (· / n) e
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at a'
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb] at b'
  exact ⟨a',Nat.add_left_cancel b'⟩

end Xinghan.Marked.Recall
