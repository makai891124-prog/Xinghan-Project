import FifteenPathSplit

/-!
每次把最大一份给当前剩余长度最长的组即可。交换证明保证平手任选。不需要枚举分组、答卷或询问树。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

abbrev Need := Nat → Nat

def can (a : Need) (d : Nat) :=
  ∃ l : List Nat, l.length=d ∧ ∀ i, a i ≤ grant l i

def spend (a : Need) (i d : Nat) : Need :=
  fun j => if i=j then a j-(2^d-1) else a j

def rename (i j k : Nat) := if k=i then j else k

theorem move_grant (i j : Nat) (l : List Nat) :
    grant l i ≤ grant (l.map (rename i j)) j := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons k l ih =>
    rw [grant,List.map_cons,grant,List.length_map]
    apply Nat.add_le_add ih
    by_cases h : k=i
    · subst k;simp [rename]
    simp [h]

theorem keep_grant {i k} (h : k≠i) (j : Nat) (l : List Nat) :
    grant l k ≤ grant (l.map (rename i j)) k := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    rw [grant,List.map_cons,grant,List.length_map]
    apply Nat.add_le_add ih
    by_cases g : x=k
    · subst x;simp [rename,h]
    simp [g]

/-- If the largest group didn't receive the first token, it survived on
    the remaining tokens alone. These sum to at most the first token.
    Give the first to the largest, and all its old tokens to the displaced group. -/
theorem greedy {a : Need} {i : Nat} (m : ∀ j, a j≤a i) (d : Nat) :
    can a (d+1) ↔ can (spend a i d) d := by
  constructor
  · rintro ⟨l,y,b⟩
    cases l with
    | nil => simp at y
    | cons j l =>
      simp at y
      subst d
      by_cases u : i=j
      · subst j
        refine ⟨l,rfl,fun k => ?_⟩
        have h := b k
        rw [grant] at h
        by_cases r : i=k
        · rw [ite_eq_left r] at h
          rw [spend,ite_eq_left r];omega
        rw [ite_eq_right r] at h
        rw [spend,ite_eq_right r];omega
      have x := b i
      rw [grant,ite_eq_right (Ne.symm u),Nat.add_zero] at x
      have p := grant_bound l i
      refine ⟨l.map (rename i j),List.length_map _,fun k => ?_⟩
      by_cases r : k=i
      · subst k;rw [spend,ite_eq_left rfl];omega
      rw [spend,ite_eq_right (Ne.symm r)]
      by_cases v : k=j
      · subst k
        exact Nat.le_trans (m j) (Nat.le_trans x (move_grant i j l))
      have w := b k
      rw [grant,ite_eq_right (Ne.symm v),Nat.add_zero] at w
      exact Nat.le_trans w (keep_grant r j l)
  rintro ⟨l,rfl,b⟩
  refine ⟨i::l,rfl,fun k => ?_⟩
  have h := b k
  rw [grant]
  by_cases r : i=k
  · rw [spend,ite_eq_left r] at h
    rw [ite_eq_left r];omega
  rw [spend,ite_eq_right r] at h
  rw [ite_eq_right r,Nat.add_zero]
  exact h

theorem exhausted (a : Need) : can a 0 ↔ ∀ i, a i=0 := by
  constructor
  · rintro ⟨l,h,r⟩
    have u := List.eq_nil_of_length_eq_zero h
    subst l
    intro i
    have := r i
    simpa [grant] using this
  intro h; exact ⟨[],rfl,fun i => by rw [h];exact Nat.zero_le _⟩

end Xinghan.Marked.Contact.Span.Echo.Local
