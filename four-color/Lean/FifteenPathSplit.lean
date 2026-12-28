import FifteenPathBuild

/-!
对于长度相差至多一的两组，只须把最大的容量交给较长组，其余全交给较短组。较短组不能借另一组的一小部分。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

variable {s : Blocks n} {i j d : Nat}

theorem grant_bound (l : List Nat) (i : Nat) :
    grant l i + l.length + 1 ≤ 2^l.length := by
  induction l with
  | nil => simp [grant]
  | cons j l ih =>
    rw [List.length_cons,Nat.pow_succ,grant]
    split <;> omega

theorem one_group (d i : Nat) :
    grant (List.replicate d i) i + d + 1 = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ,grant,ite_eq_left rfl,List.length_replicate,Nat.pow_succ]
    omega

theorem smaller (h : deals s (d+1)) (u : i≠j) (k : size s j ≤ size s i) :
    size s j+d+1≤2^d := by
  obtain ⟨l,r,g⟩ := h
  cases l with
  | nil => simp at r
  | cons x l =>
    simp at r
    subst d
    by_cases z : x=j
    · have y := g i
      rw [grant,ite_eq_right (by omega)] at y
      have := grant_bound l i
      omega
    have y := g j
    rw [grant,ite_eq_right z] at y
    have := grant_bound l j
    omega

theorem balanced_deal (u : i≠j) (p : size s i≤size s j+1)
    (a : ∀ x, x≠i → x≠j → size s x=0) (r : 0<d)
    (b : size s j+d+1≤2^d) : deals s (d+1) := by
  refine ⟨i::List.replicate d j,by simp,?_⟩
  intro x
  by_cases y : x=i
  · subst x;rw [grant,ite_eq_left rfl,List.length_replicate];omega
  by_cases v : x=j
  · subst x
    rw [grant,ite_eq_right u]
    have := one_group d j
    omega
  rw [a x y v]
  exact Nat.zero_le _

/-- Two balanced groups, for at least two spare questions. -/
theorem two_paths (o : Order s) (u : i≠j)
    (k : size s j≤size s i) (p : size s i≤size s j+1)
    (a : ∀ x, x≠i → x≠j → size s x=0) (r : 0<d) :
    Walk o (n+(d+1)) (fun _ => 0) ↔ size s j+d+1≤2^d := by
  rw [path_exact]
  exact ⟨fun h => smaller h u k,balanced_deal u p a r⟩

end Xinghan.Marked.Contact.Span.Echo.Local
