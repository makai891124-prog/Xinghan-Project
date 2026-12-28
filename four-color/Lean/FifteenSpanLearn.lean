import FifteenSpanPrice

/-!
未知坐标逐个恢复。一个值累计得到 m+1 次确认就可以进入下一位，少数的票数从剩余容错数中扣除。
-/
namespace Xinghan.Marked.Contact.Span
open Q

variable {n : Nat} {p : Word n → Prop} {c : Cost n} {e s t m : Nat}

def Apart (p : Word n → Prop) (c : Cost n) (e : Nat) (L : List (Fin n)) :=
  ∀ x y, p x → p y → c x ≤ e → c y ≤ e → (∀ i ∈ L, x i=y i) → x=y

theorem shrink {L : List (Fin n)} (a : Apart p c e L) (q : Query n) (b : Bool) :
    Apart p (after c q b) e L := by
  intro x y px py cx cy
  simp only [after] at cx cy
  exact a x y px py (by omega) (by omega)

theorem time_for (d : Nat) {s t i j m : Nat} (few : i ≤ m) (full : j=m+1)
    (budget : (d+1)*(m+1)+m ≤ t+i+j) (limit : s=m-i) :
    d*(s+1)+s ≤ t := by
  have := Nat.mul_le_mul_left d (show s+1 ≤ m+1 by omega)
  rw [Nat.succ_mul] at budget
  omega

/-- Repeatedly read the same cross-pair until one count reaches m+1.
    The other count has been spent and decreases the remaining allowance. -/
theorem votes {L : List (Fin n)} (k : Fin n)
    (ih : ∀ {c : Cost n} {r t}, Apart p c e L → (∀ x, p x → e ≤ c x+r) →
      L.length*(r+1)+r ≤ t → Learn e p c t)
    (t a b : Nat)
    (sep : Apart p c e (k::L))
    (fee : ∀ x, p x → e + (if x k then a else b) ≤ c x+m)
    (budget : (L.length+1)*(m+1)+m ≤ t+a+b)
    (stop : a ≤ m ∨ b ≤ m) (cap : a ≤ m+1 ∧ b ≤ m+1) : Learn e p c t := by
  have aux : ∀ {c : Cost n} (t a b : Nat), Apart p c e (k::L) →
      (∀ x, p x → e + (if x k then a else b) ≤ c x+m) →
      (L.length+1)*(m+1)+m ≤ t+a+b →
      (a ≤ m ∨ b ≤ m) → (a ≤ m+1 ∧ b ≤ m+1) → Learn e p c t := by
    intro d time
    induction time using Nat.strongRecOn generalizing d with
    | ind time next =>
      intro i j sp history large last lim
      by_cases z : i=m+1
      · have known (x) (px : p x) (cx : d x ≤ e) : x k=false := by
          have hx := history x px
          cases u : x k
          · rfl
          rw [u] at hx
          simp at hx
          omega
        apply ih (r:=m-j) _ _ (time_for _ (by omega) z (by omega) rfl)
        · intro x y px py cx cy sub
          apply sp x y px py cx cy
          intro t₀ ht
          rcases List.mem_cons.mp ht with rfl|h
          · exact (known x px cx).trans (known y py cy).symm
          exact sub t₀ h
        intro x px
        have u := history x px
        split at u <;> omega
      by_cases z' : j=m+1
      · have known (x) (px : p x) (cx : d x ≤ e) : x k=true := by
          have hx := history x px
          cases u : x k
          · rw [u] at hx
            simp at hx
            omega
          rfl
        apply ih (r:=m-i) _ _ (time_for _ (by omega) z' large rfl)
        · intro x y px py cx cy sub
          apply sp x y px py cx cy
          intro t₀ ht
          rcases List.mem_cons.mp ht with rfl|h
          · exact (known x px cx).trans (known y py cy).symm
          exact sub t₀ h
        intro x px
        have u := history x px
        split at u <;> omega
      have live : time>0 := by rw [Nat.succ_mul] at large;omega
      have h : Learn e p d (time-1+1) := by
        apply Learn.ask (probe k)
        intro b₀
        cases b₀ with
        | false =>
          refine next (time-1) (by omega) (i+1) j (shrink sp _ _) ?_ (by omega)
            (by omega) (by omega)
          intro x px
          have u := history x px
          simp only [after,bill,reads]
          cases h : x k <;> simp [h] at u ⊢ <;> omega
        | true =>
          refine next (time-1) (by omega) i (j+1) (shrink sp _ _) ?_ (by omega)
            (by omega) (by omega)
          intro x px
          have u := history x px
          simp only [after,bill,reads]
          cases h : x k <;> simp [h] at u ⊢ <;> omega
      rwa [Nat.sub_add_cancel live] at h
  exact aux t a b sep fee budget stop cap


theorem all_votes {L : List (Fin n)} (sep : Apart p c e L)
    (fee : ∀ x, p x → e ≤ c x+m)
    (budget : L.length*(m+1)+m ≤ t) : Learn e p c t := by
  induction L generalizing c m t with
  | nil =>
    exact Learn.done (fun x y px py cx cy => sep x y px py cx cy (by simp))
  | cons i L ih =>
    apply votes (m:=m) i (fun h f t₀ => ih h f t₀) t 0 0 sep
    · simpa using fee
    · simpa using budget
    · omega
    omega

theorem upper {L : List (Fin n)} {base : Word n}
    (budget : L.length*(e+1)+e ≤ t) : Learnable L base e t := by
  apply all_votes _ _ budget
  · intro x y a b _ _ test
    funext i
    by_cases h : i ∈ L
    · exact test i h
    exact (a i h).trans (b i h).symm
  simp

theorem exact_time {L : List (Fin n)} (nd : L.Nodup) (pos : L ≠ [])
    (base : Word n) (e t : Nat) : Learnable L base e t ↔ L.length*(e+1)+e ≤ t :=
  ⟨fun h => lower h nd pos,upper⟩

theorem all_bits (h : 0 < n) (base : Word n) (e t : Nat) :
    Learnable (List.finRange n) base e t ↔ n*(e+1)+e ≤ t := by
  rw [exact_time (List.nodup_finRange n) (List.length_pos_iff.mp (by simpa)),
    List.length_finRange]

end Xinghan.Marked.Contact.Span
