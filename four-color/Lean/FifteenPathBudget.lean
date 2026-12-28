import FifteenPathCapacity

/-!
任意多组、任意询问树、整次允许一次错报的必要条件。d 个冗余位对应 d 个从大到小的整数 2^(d-1)-1，…，1，0，每个只能给一组。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

variable {s : Blocks n} {c : Spent n} {t : Nat}

/-- The controller can select the next group and question from the entire
    transcript. A declared group has to contain the effective support. -/
inductive Survey (s : Blocks n) : Nat → Spent n → Prop where
  | done {t : Nat} {c : Spent n} (h : ∀ x y, c x ≤ 1 → c y ≤ 1 → x=y) : Survey s t c
  | query {t : Nat} {c : Spent n} {i : Nat} {q : Link} (g : confined s i q)
      (h : ∀ b, Survey s t (step c q b)) : Survey s (t+1) c

theorem Survey.forget (h : Survey s t c) : Solves t c := by
  induction h with
  | done r => exact Solves.done r
  | query _ _ r => exact Solves.query _ r

theorem closed_room (h : Hist s c)
    (u : ∀ x y, c x ≤ 1 → c y ≤ 1 → x=y) (t : Nat) :
    room s c t := by
  have b : amount n (clean c)≤1 := by
    apply one_sum
    · intro w;unfold clean;split <;> omega
    intro x y p q
    unfold clean at p q
    exact u x y (by split at p <;> omega) (by split at q <;> omega)
  have a : amount n (clean c)=1 := by have := positive h;omega
  refine ⟨List.replicate t 0,by simp [a],?_⟩
  intro j k m
  have p := fixed_le s c j
  have z := pow_enough k
  have e : amount n (spent s c j)=0 := by
    apply empty_sum
    intro w
    have e : c w≠1 := by
      intro v
      have y := u w (zero n) (by omega) (by rw [h.origin];omega)
      rw [y,h.origin] at v
      contradiction
    simp [spent,e]
  rw [e,a,Nat.mul_one,Nat.add_zero]
  omega

theorem account (z : Survey s t c) (h : Hist s c) : room s c t := by
  induction z with
  | done u => exact closed_room h u _
  | @query t c i q g y ih =>
    have next := ih false (h.next g)
    by_cases f : Fresh c q
    · exact fresh_room h g f next
    exact checked_room h g f next (y true).forget

def deals (s : Blocks n) (d : Nat) :=
  ∃ l : List Nat, l.length=d ∧ ∀ j, size s j ≤ grant l j

theorem allocate {d} (z : Survey s (n+d) (fun _ => 0)) : deals s d := by
  obtain ⟨l,a,r⟩ := account z (beginHist s)
  have b : amount n (clean (fun _ => 0))=2^n := by rw [show clean (n:=n) (fun _ => 0)=(fun _ => 1) by rfl,uniform,Nat.mul_one]
  rw [b,← Nat.pow_add] at a
  have y : l.length=d := by
    rcases Nat.lt_trichotomy l.length d with v|v|v
    · have p : 2^(n+l.length)<(2:Nat)^(n+d) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    · exact v
    have p : 2^(n+d)<(2:Nat)^(n+l.length) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  refine ⟨l,y,fun j => ?_⟩
  have p := r j (size s j) (by
    change 2^size s j≤amount n (alone s j)
    simp only [isolated,Nat.le_refl])
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_right _ _) p)
    (positive (beginHist s))

end Xinghan.Marked.Contact.Span.Echo.Local
