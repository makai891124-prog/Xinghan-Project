import FifteenOriginBits

/-!
将逐边接长的任意带号路线读成同一组地点的离散时间序列。
-/
namespace Xinghan.Marked.Moving

open Exchange Compass DASMobius

variable {S : Type} {A : S → S → Prop} {i j : S}
variable {n : Nat} {w v : S → S → Bool} {b : Bool} {p : Fin n → S}

def pathSign (w : S → S → Bool) (q : Nat → S) (k : Nat) :=
  signProd k fun i => spin (w (q i) (q (i+1)))

def Uses (A : S → S → Prop) (q : Nat → S) (k : Nat) :=
  ∀ i, i < k → A (q i) (q (i+1))

def follow (q : Nat → S) (k : Nat) (z : S) (i : Nat) := if i ≤ k then q i else z

theorem one_more {q : Nat → S} {k : Nat} {z : S}
    (h : Uses A q k) (m : A (q k) z) : Uses A (follow q k z) (k+1) := by
  intro i n
  by_cases t : i=k
  · subst i; simpa [follow, Nat.not_succ_le_self] using m
  rw [follow,follow,ite_eq_left (by omega : i≤k),ite_eq_left (by omega : i+1≤k)]
  exact h i (by omega)

theorem path_change (q : Nat → S) (k : Nat) (z : S) (w : S → S → Bool) :
    pathSign w (follow q k z) (k+1) = pathSign w q k * spin (w (q k) z) := by
  have u : pathSign w (follow q k z) k = pathSign w q k := by
    apply signProd_congr
    intro i m
    rw [follow,follow,ite_eq_left (by omega : i≤k),ite_eq_left (by omega : i+1≤k)]
  change pathSign w (follow q k z) k * spin (w (follow q k z k) (follow q k z (k+1))) = _
  rw [u]; simp [follow, Nat.not_succ_le_self]

theorem unroll (l : Route A w i j b) :
    ∃ k, ∃ q : Nat → S, q 0 = i ∧ q k = j ∧ Uses A q k ∧ pathSign w q k = spin b := by
  induction l with
  | stay => exact ⟨0,fun _ => i,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim,rfl⟩
  | @next a z t u e ih =>
    obtain ⟨k,q,q0,qk,g,p⟩ := ih
    subst a
    refine ⟨k+1,follow q k z,by simpa [follow] using q0,by simp [follow, Nat.not_succ_le_self],one_more g e,?_⟩
    rw [path_change,p,spin_xor]

end Xinghan.Marked.Moving
