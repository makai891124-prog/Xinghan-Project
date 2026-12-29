import FifteenFlatDouble

/-!
每一步都能自由选取薄侧或厚侧来设计下一问。真正放点时只记下问了哪条边。低阶为零保证最后一个奇偶值相同。
-/
namespace Xinghan.Marked.Flat

open Sector
variable {ι : Type}

def below (s : Table ι) (k : Nat) :=
  ∀ q : List ι, q.length<k → moment s q=false

def take (s : Table ι) (i : ι) (b : Bool) := side s [i] b

theorem both (s : Table ι) (i : ι) (q : List ι) :
    moment s q = (moment (take s i false) q ^^ moment (take s i true) q) := by
  unfold moment take side
  rw [select,select,← add]
  apply same
  intro x _
  cases linear [i] x <;> simp

theorem one_step {s : Table ι} {k i b} (v : below s (k+1)) (q : List ι)
    (u : q.length≤k) :
    moment s (i::q)=moment (take s i b) q := by
  rw [next_moment]
  cases b with
  | true => rfl
  | false =>
    have h := both s i q
    rw [v _ (by omega)] at h
    change moment (take s i true) q=_
    cases t : moment (take s i true) q <;> simp [t] at * <;> exact h

theorem below_step {s : Table ι} {k} (v : below s (k+1)) (i b) :
    below (take s i b) k := by
  intro q u
  rw [← one_step v q (Nat.le_of_lt u)]
  exact v _ (by simp [u])

/-- The list records which physical coordinate was chosen and which
    side was used to guide selection. Only the coordinate is marked. -/
def follow : Table ι → List (ι × Bool) → Table ι
  | s,[] => s
  | s,(i,b)::l => follow (take s i b) l

theorem corner {s : Table ι} (p : List (ι × Bool)) (v : below s p.length) :
    moment s (p.map Prod.fst)=decide ((follow s p).length%2=1) := by
  induction p generalizing s with
  | nil => exact constant_term _
  | cons a p ih =>
    obtain ⟨i,b⟩ := a
    rw [List.length_cons] at v
    rw [follow,List.map_cons,one_step (i:=i) (b:=b) v _ (by simp)]
    exact ih (below_step v i b)


theorem small_half {s : Table ι} (f : s.Nodup) (a : 2≤s.length) :
    ∃ i b, take s i b≠[] ∧ 2*(take s i b).length≤s.length := by
  obtain ⟨i,u,v⟩ := split_column f a
  have l := length_sum s [i]
  by_cases t : 2*(side s [i] true).length≤s.length
  · exact ⟨i,true,u,t⟩
  exact ⟨i,false,v,by unfold take;omega⟩

def Short : Table ι → List (ι × Bool) → Prop
  | _,[] => True
  | s,(i,b)::p => take s i b≠[] ∧ 2*(take s i b).length≤s.length ∧ Short (take s i b) p

theorem planned {s : Table ι} {k} (v : below s k) (n : s≠[]) (f : s.Nodup) :
    ∃ p : List (ι × Bool), p.length=k ∧ Short s p := by
  induction k generalizing s with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ k ih =>
    have a : dark s k := fun q h => v q (Nat.lt_succ_of_le h)
    obtain ⟨i,b,u,r⟩ := small_half f (at_least_two a n)
    obtain ⟨p,l,t⟩ := ih (below_step v i b) u (distinct_side f _ _)
    exact ⟨(i,b)::p,by simp [l],u,r,t⟩

theorem reduction {s : Table ι} {p} (n : s≠[]) (r : Short s p) :
    follow s p≠[] ∧ 2^p.length*(follow s p).length≤s.length := by
  induction p generalizing s with
  | nil => simp [follow,n]
  | cons a p ih =>
    obtain ⟨i,b⟩ := a
    obtain ⟨u,l,t⟩ := r
    obtain ⟨m,w⟩ := ih u t
    refine ⟨m,?_⟩
    rw [follow,List.length_cons,Nat.pow_succ,Nat.mul_right_comm]
    omega

theorem isolates {s : Table ι} {p} (n : s≠[]) (r : Short s p)
    (small : s.length<2^(p.length+1)) : (follow s p).length=1 := by
  obtain ⟨u,l⟩ := reduction n r
  have t : (follow s p).length≠0 := fun h => u (List.eq_nil_of_length_eq_zero h)
  rw [Nat.pow_succ] at small
  have z : (follow s p).length<2 := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt l small)
  omega


variable {α : Type} {s : List α} {f : Reader α ι} {photo : α → Mask ι}
  {q : List ι} {p : List (ι × Bool)}

theorem low_prefix {k} (h : paired f photo) (a : lower_zero s f (q.length+2*k)) :
    below (inside s f photo q) k := by
  intro w t
  rw [← snapshot _ h]
  apply a;rw [List.length_append,twice_length];omega

theorem route_value (h : paired f photo) (a : lower_zero s f (q.length+2*p.length)) :
    read s f (repeatTwo (p.map Prod.fst)++q) =
      decide ((follow (inside s f photo q) p).length%2=1) := by
  rw [snapshot _ h,corner p (low_prefix h a)]

theorem every_short (h : paired f photo) (a : lower_zero s f (q.length+2*p.length))
    (n : inside s f photo q≠[]) (r : Short (inside s f photo q) p)
    (small : (inside s f photo q).length<2^(p.length+1)) :
    read s f (repeatTwo (p.map Prod.fst)++q)=true := by
  rw [route_value h a,isolates n r small];rfl

theorem below_route {k} (h : paired f photo) (a : lower_zero s f (q.length+2*k))
    (b : p.length<k) : (follow (inside s f photo q) p).length%2=0 := by
  have l := low_prefix h a
  have z := corner p (s:=inside s f photo q)
    (fun w v => l w (Nat.lt_trans v b))
  rw [l _ (by simpa using b)] at z
  simp at z;omega

end Xinghan.Marked.Flat
