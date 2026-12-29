import FifteenTurnGhost

/-!
正模数 d 下，每一组可实现的观测都恰有 gcd(d,6) 个余数解。构造全部解，并用 11、4 行证明它们不同。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

def Matches (d : Nat) (X Y : Crowd) := ∀ i<31,X i%d=Y i%d

theorem records (p : Nat → Bool) (h : Matches d X Y) (v : n≤31) :
    tally X p n%d=tally Y p n%d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,tally,Nat.add_mod,Nat.add_mod (tally Y p n),ih (by omega)]
    split
    · rw [h _ (by omega)]
    rfl

theorem muted (a : Armed L) (v : Agree d L X Y) :
    left X lastTwo*6%d=left Y lastTwo*6%d := by
  have h : Matches d (scale 6 X) (scale 6 Y) := by
    intro i t
    rw [scale,scale,Nat.mul_comm,Nat.mul_comm 6]
    exact double_pin a v t
  have k := records (dark lastTwo) h (Nat.le_refl _)
  rw [expand_group,expand_group,Nat.mul_comm,Nat.mul_comm 6] at k
  exact k

theorem difference (u : 0<d) (h : n*6%d=m*6%d) :
    ∃ k<d,k*6%d=0 ∧ (n+k)%d=m%d := by
  let k := (m+(d-1)*n)%d
  have t : (n+k)%d=m%d := by
    rw [show k=(m+(d-1)*n)%d from rfl,Nat.add_mod_mod,show n+(m+(d-1)*n)=m+((d-1)*n+n) by omega,
      ← Nat.succ_mul,show (d-1).succ=d by omega,Nat.add_mul_mod_self_left]
  refine ⟨k,Nat.mod_lt _ u,?_,t⟩
  have z : (n*6+k*6)%d=(n*6+0)%d := by
    rw [← Nat.add_mul,← Nat.mod_mul_mod,t,Nat.mod_mul_mod,Nat.add_zero,h]
  simpa only [Nat.zero_mod] using (mod_cancel _ _ _ _).mp z

theorem translates (u : 0<d) (p : Armed L) (q : Compatible L)
    (h : Agree d L X Y) :
    ∃ i<pieces d,Matches d (addLayer X (pace d*i)) Y := by
  obtain ⟨k,v,t,g⟩ := difference u (muted p h)
  obtain ⟨i,b,rfl⟩ := copies v t
  have s := hidden t q X
  have z : Agree d L (addLayer X (pace d*i)) Y :=
    ⟨s.1.symm.trans h.1,fun l a n => (s.2 _ a n).symm.trans (h.2 _ a n)⟩
  exact ⟨i,b,one_extra p z ((pair_shift t X).trans g)⟩

theorem placement (i d : Nat) : pace d*i*6%d=0 :=
  (roots _ _).mpr (Nat.dvd_mul_right _ _)

theorem apart (u : 0<d) (a : i<pieces d) (b : j<pieces d)
    (h : Matches d (addLayer X (pace d*i)) (addLayer X (pace d*j))) : i=j := by
  have v : left (addLayer X (pace d*i)) lastTwo%d=
      left (addLayer X (pace d*j)) lastTwo%d := records _ h (Nat.le_refl _)
  rw [pair_shift (placement ..),pair_shift (placement ..),mod_cancel,
    Nat.mod_eq_of_lt (interval u a),Nat.mod_eq_of_lt (interval u b)] at v
  exact Nat.mul_left_cancel (step_pos u) v

theorem number (u : 0<d) (p : Armed L) (q : Compatible L) (X : Crowd) :
    (∀ i<pieces d,Agree d L X (addLayer X (pace d*i))) ∧
    (∀ i<pieces d,∀ j<pieces d,Matches d (addLayer X (pace d*i))
      (addLayer X (pace d*j)) → i=j) ∧
    (∀ Y,Agree d L X Y → ∃ i<pieces d,Matches d (addLayer X (pace d*i)) Y) :=
  ⟨fun _ _ => hidden (placement ..) q X,fun _ a _ b => apart u a b,
    fun _ h => translates u p q h⟩

end Xinghan.Marked.Listen.Hear.Census.Turn
