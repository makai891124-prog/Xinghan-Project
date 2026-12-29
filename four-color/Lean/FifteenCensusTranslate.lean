import FifteenCensusPrices

/-!
对任意正模数，如一份轮表能从所有输入中唯一认出某个输入的各组余数，它已经能认出所有输入的各组余数。即使按已读结果选择下一轮也逃不开下界。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {X Y : Crowd} {p q : Nat → Bool}

def Pins (d : Nat) (X : Crowd) (P : List (List Border)) :=
  ∀ Y,Agree d P X Y → ∀ i<31,X i%d=Y i%d

def shift (d : Nat) (X Y Z : Crowd) := plus X (plus Y (scale (d-1) Z))

theorem mod_cancel (a b m d : Nat) : (m+a)%d=(m+b)%d ↔ a%d=b%d := by
  rw [Nat.mod_eq_mod_iff,Nat.mod_eq_mod_iff]
  constructor <;> rintro ⟨k,j,h⟩ <;> exact ⟨k,j,by omega⟩

theorem cancel_right (a b m d : Nat) : (a+m)%d=(b+m)%d ↔ a%d=b%d := by
  rw [Nat.add_comm a m,Nat.add_comm b m,mod_cancel]

theorem translate (u : 0<d) (m a b : Nat) :
    m%d=(m+(a+(d-1)*b))%d ↔ b%d=a%d := by
  rw [← cancel_right _ _ b d]
  have r : (d-1)*b+b=d*b := by rw [← Nat.succ_mul,show (d-1).succ=d by omega]
  rw [Nat.add_assoc m,Nat.add_assoc a,r,← Nat.add_assoc m a,Nat.add_mul_mod_self_left,mod_cancel]

theorem change (X Y Z : Crowd) (l : List Border) (u : 0<d) :
    left X l%d=left (shift d X Y Z) l%d ↔ left Z l%d=left Y l%d := by
  rw [shift,join,join]
  have h : left (scale (d-1) Z) l=(d-1)*left Z l := expand_group ..
  rw [h,translate u]

theorem anywhere (u : 0<d) (v : Pins d X P) : Reads d P := by
  intro Z Y h i a
  have k : Agree d P X (shift d X Y Z) :=
    ⟨(change _ _ _ _ u).mpr h.1,fun l r n => (change _ _ _ _ u).mpr (h.2 _ r _)⟩
  exact (translate u (X i) (Y i) (Z i)).mp (v _ k _ a)

theorem at_every (u : 0<d) : Pins d X P ↔ Reads d P :=
  ⟨anywhere u,fun a => a X⟩

theorem adaptive_even (u : 0<d) (v : d%2=0) (a : Pins d X P) (h : proper P) :
    9≤P.length ∧ 1293≤bill P := by
  have t := anywhere u a
  exact ⟨(even_nine u v).2.2 P t,(joint_prices.2.2 _ u v).2.2 _ h t⟩

theorem adaptive_mod (u : 1<d) (a : Pins d X P) (h : proper P) :
    8≤P.length ∧ 1144≤bill P := by
  have v := count_lower u (anywhere (by omega) a)
  have := base_cost h
  exact ⟨v,by omega⟩

end Xinghan.Marked.Listen.Hear.Census
