import FifteenCensusExtra

/-!
整数与奇数模数下，前八轮均可还原。偶数模数下的任何还原方案也必须能还原模二的输入。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {X Y : Crowd} {p q : Nat → Bool}

def residue (P : List (List Border)) (d : Nat) (X : Crowd) :=
  (rows P).map fun l => left X l%d

theorem count_lower (u : 1<d) (h : Reads d P) : 8≤P.length := by
  obtain ⟨R,r,s,w⟩ := shortened P
  have f : Identifies (residue R d) d := by
    intro X Y x y a
    have p : same d (rows R) X Y := line (s:=rows R)
      (f:=fun t => left X t%d) (g:=fun t => left Y t%d) a
    intro i b
    have e := h X Y (w _ _ _ (outline s p)) _ b
    rwa [Nat.mod_eq_of_lt (x _ b),Nat.mod_eq_of_lt (y _ b)] at e
  have g (X : Crowd) (_ : ∀ i<31,X i<d) :
      (residue R d X).length=1+4*R.length ∧ ∀ i∈residue R d X,i<d := by
    refine ⟨by rw [residue,List.length_map,row_size],?_⟩
    intro i t
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp t
    exact Nat.mod_lt _ (by omega)
  have k := capacity (by omega : 0<d) _ g f
  apply Classical.byContradiction
  intro v
  exact Nat.not_lt_of_ge k (Nat.pow_lt_pow_right u (by omega))

def scale (k : Nat) (X : Crowd) : Crowd := fun i => k*X i

theorem expand_group (k : Nat) (X : Crowd) (p : Nat → Bool) (n : Nat) :
    tally (scale k X) p n=k*tally X p n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,tally,ih,Nat.mul_add]
    split <;> simp [scale]

theorem scaled (k : Nat) (h : left X l%d=left Y l%d) :
    left (scale k X) l%(k*d)=left (scale k Y) l%(k*d) := by
  simp only [left] at *
  rw [expand_group,expand_group,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,h]

theorem reduce_mod (a : 0<k) (h : Reads (k*d) P) : Reads d P := by
  intro X Y u i b
  have v : Agree (k*d) P (scale k X) (scale k Y) :=
    ⟨scaled _ u.1,fun L t n => scaled _ (u.2 L t n)⟩
  have z := h _ _ v _ b
  rw [scale,scale,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at z
  exact Nat.mul_left_cancel a z

theorem double_mod (u : 0<d) (t : d%2=1) (a b : Nat)
    (h : a*2%d=b*2%d) : a%d=b%d := by
  have f (x : Nat) : x*2%d=if x%d*2<d then x%d*2 else x%d*2-d := by
    have z := Nat.mod_lt x u
    rw [Nat.mul_two,Nat.add_mod,← Nat.mul_two]
    split
    · exact Nat.mod_eq_of_lt ‹_›
    rw [Nat.mod_eq_sub_mod (by omega : x%d*2≥d),Nat.mod_eq_of_lt (by omega : x%d*2-d<d)]
  rw [f,f] at h
  split at h <;> split at h <;> omega

theorem odd_case (a : d%2=1) : Reads d eight := by
  intro X Y g i b
  have h := consequence (certify first_ok) g b
  have q := Int.ofNat_inj.mp (show ((X i*2%d:Nat):Int)=((Y i*2%d:Nat):Int) by
    rw [Int.natCast_emod,Int.natCast_emod,Int.natCast_mul,Int.natCast_mul]
    exact h)
  exact double_mod (by omega) a _ _ q

end Xinghan.Marked.Listen.Hear.Census
