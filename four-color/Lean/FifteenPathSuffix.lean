import FifteenPathTape

/-!
相邻差沿每个独立组累加。一次听错的影响恰是一组里某个后缀全部反向，绝不会跳到另一组。每个组与断点至多对应一个真实词。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

variable {s : Blocks n} {o : Order s} {c : Spent n} {z : Reads} {i j k t : Nat}

def predict (z : Reads) (i : Nat) : Nat → Bool
  | 0 => false
  | k+1 => predict z i k ^^ z (i,k)

def quiet (o : Order s) (z : Reads) (w : Word n) :=
  ∀ j k, k≤size s j → atPos o w j k=predict z j k

def shifted (o : Order s) (z : Reads) (i p : Nat) (w : Word n) :=
  ∀ j k, k≤size s j →
    (atPos o w j k ^^ predict z j k)=decide (j=i ∧ p<k)

def rest (o : Order s) (z : Reads) (a : Nat → Nat) (c : Spent n) :=
  ∀ w, c w ≤ 1 → quiet o z w ∨ (c w=1 ∧
    ∃ i p, a i≤p ∧ p<size s i ∧ shifted o z i p w)

theorem cumulate (o : Order s) (v : Word n) (z : Reads) (j k) :
    (atPos o v j (k+1) ^^ predict z j (k+1)) =
      ((atPos o v j k ^^ predict z j k) ^^ (ask v (compare o (j,k)) ^^ z (j,k))) := by
  simp only [atPos,ask,compare,predict]
  cases wire v (o.pos j (k+1)) <;> cases wire v (o.pos j k) <;>
    cases predict z j k <;> cases z (j,k) <;> rfl

theorem start {l : List Index} (h : seen o l z c)
    (r : ∀ x, x∈l ↔ Legal s x) :
    rest o z (fun _ => 0) c := by
  intro w u
  rcases h w u with good|⟨g,⟨i,p⟩,v,bad⟩
  · left
    intro j k t
    induction k with
    | zero => simp [atPos,predict,o.ref,wire_zero]
    | succ k ih =>
      have a := cumulate o w z j k
      have b := good (j,k) ((r _).mpr t)
      simpa [b,ih (by omega)] using a
  right
  refine ⟨g,i,p,Nat.zero_le _,(r _).mp v,?_⟩
  intro j k t
  induction k with
  | zero => simp [atPos,predict,o.ref,wire_zero]
  | succ k ih =>
    rw [cumulate,ih (by omega),bad (j,k) ((r _).mpr t)]
    by_cases e : j=i
    · subst j
      rcases Nat.lt_trichotomy k p with a|a|a
      · simp [Nat.ne_of_lt a,show ¬p<k by omega,show ¬p<k+1 by omega]
      · subst k;simp
      simp [Nat.ne_of_gt a,a,show p<k+1 by omega]
    simp [e]

theorem one_quiet {w v : Word n} (h : quiet o z w) (g : quiet o z v) : w=v :=
  o.identify _ _ (fun i k a => (h i k a).trans (g i k a).symm)

theorem one_shift {w v : Word n} {p} (h : shifted o z i p w) (g : shifted o z i p v) :
    w=v := by
  apply o.identify
  intro j k a
  have u := (h j k a).trans (g j k a).symm
  cases e : predict z j k <;> simp [e] at u <;> exact u

end Xinghan.Marked.Contact.Span.Echo.Local
