import FifteenTurnPrograms

/-!
只旋转同一套有向问序。两套各九轮的显式解码表，合用一个方向。除整数外还要看余数。只多读 11、4 两问过后的人数，所有模数一起还原。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}
variable {f g : List Frame}
variable {X Y Z : Crowd} {d : Nat}

def dawn : List Frame := [
    ⟨.a,false,true,false,false⟩,
    ⟨.b,true,false,true,true⟩,
    ⟨.z,false,false,true,false⟩,
    ⟨.z,true,true,true,false⟩,
    ⟨.b,true,true,false,true⟩,
    ⟨.a,true,true,true,false⟩,
    ⟨.z,true,false,false,false⟩,
    ⟨.b,false,false,true,false⟩,
    ⟨.b,false,true,true,true⟩]

def dusk : List Frame := [
    ⟨.z,true,false,true,true⟩,
    ⟨.z,true,true,false,true⟩,
    ⟨.b,false,false,true,false⟩,
    ⟨.a,true,false,false,false⟩,
    ⟨.b,true,false,false,false⟩,
    ⟨.z,false,true,true,true⟩,
    ⟨.a,true,true,false,true⟩,
    ⟨.a,false,false,false,true⟩,
    ⟨.b,true,true,true,false⟩]

def pair (L : Cycle) := L++[[rim 11,rim 4]]

def Armed (L : Cycle) := Decodes L 6 ∧ Decodes (pair L) 1 ∧
    (∃ r∈L,r.take 1=[rim 11])

theorem nine_turns : dawn.length=9 ∧ dusk.length=9 ∧ rightHanded dawn ∧ rightHanded dusk := by
  simp only [rightHanded,← List.all_eq_true]
  decide +kernel

theorem double_pin (u : Armed L) (a : Agree d L X Y) (v : i<31) :
    X i*6%d=Y i*6%d := by
  have m := consequence u.1 a v
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_emod,Int.natCast_mul,Int.natCast_mul]
  exact m

theorem exact_board (u : Armed L) : Reads 0 L := by
  intro X Y a i v
  have g := double_pin u a v
  rw [Nat.mod_zero,Nat.mod_zero] at g
  omega

theorem one_extra (u : Armed L) (a : Agree d L X Y)
    (p : left X lastTwo%d=left Y lastTwo%d) : ∀ i<31,X i%d=Y i%d := by
  apply unit u.2.1
  refine ⟨a.1,?_⟩
  intro l h n
  rcases List.mem_append.mp h with k|k
  · exact a.2 _ k n
  have t : l=lastTwo := List.mem_singleton.mp k
  rw [t]
  match n with
  | 0 => exact a.1
  | 1 =>
    obtain ⟨r,z,w⟩ := u.2.2
    have q := a.2 _ z 1
    rw [w] at q
    exact q
  | m+2 => rw [List.take_of_length_le (by change 2≤m+2;omega : lastTwo.length≤m+2)];exact p

end Xinghan.Marked.Listen.Hear.Census.Turn
