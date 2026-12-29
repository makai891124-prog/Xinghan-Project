import FifteenRecallCuts

/-!
每段长 l 贡献 min(l+1,2n) 倍，包含最老的一段。给出所有状态的逆构造，因此任意编码都不能更少。
-/
namespace Xinghan.Marked.Recall

variable {n k l r a b i j : Nat} {w v t u : List Bool}
variable {s : List Nat}

theorem pack_safe (p : 0<n) (h : w.length=s.sum+k) : pack n s w<capacity n k s := by
  induction s generalizing w with
  | nil =>
    rw [pack,capacity]
    exact fits p (by simpa using h)
  | cons l s ih =>
    obtain ⟨a,b⟩ := lengths h
    have j := Nat.mul_le_mul_left (limit n l) (ih b)
    rw [Nat.mul_succ,Nat.mul_comm _ (capacity n k s)] at j
    have r := fits p a
    rw [pack,capacity]
    omega

theorem pack_eq (o : n%2=1) (a : w.length=s.sum+k) (b : v.length=s.sum+k) :
    Check n s w v ↔ pack n s w=pack n s v := by
  have p : 0<n := by omega
  induction s generalizing w v with
  | nil => exact reduced o (a.trans b.symm)
  | cons l s ih =>
    obtain ⟨u,t⟩ := lengths a
    obtain ⟨x,y⟩ := lengths b
    rw [split_check p,pack,pack,split_nat (fits p u) (fits p x)]
    exact and_congr (reduced o (u.trans x.symm)) (ih t y)

theorem pack_all (p : 0<n) (e : i<capacity n k s) :
    (witness n k s i).length=s.sum+k ∧ pack n s (witness n k s i)=i := by
  induction s generalizing i with
  | nil =>
    rw [capacity] at e
    rw [witness,List.sum_nil,Nat.zero_add,pack]
    exact exact_example e
  | cons l s ih =>
    rw [capacity] at e
    have h := radix_pos p l
    obtain ⟨x,y⟩ := ih ((Nat.div_lt_iff_lt_mul h).mpr e)
    obtain ⟨a,b⟩ := exact_example (Nat.mod_lt i h)
    have aux (t u : History) (ht : t.length=l) :
        (t++u).take l=t ∧ (t++u).drop l=u := by
      rw [←ht,List.take_left,List.drop_left]; exact ⟨rfl,rfl⟩
    rw [witness,List.length_append,a,x,List.sum_cons,Nat.add_assoc,pack,
        (aux _ _ a).1,(aux _ _ a).2,b,y,Nat.mod_add_div]
    exact ⟨rfl,rfl⟩

theorem archive (o : n%2=1) (k : Nat) (s : List Nat) :
    Optimum (lengthIs (s.sum+k)) (Check n s) (capacity n k s) (pack n s) :=
  optimal (fun _ h => pack_safe (by omega) h)
    (fun _ _ a b => pack_eq o a b)
    (witness n k s) (fun _ h => pack_all (by omega) h)

end Xinghan.Marked.Recall
