import FifteenCutPack

/-!
九个两列试件。pin i j 只允许从 i 进入，到 j 离开。小表只构造三种传入值的局部见证，任意长度的部分没有枚举。
-/
namespace Xinghan.Marked.Cut

open Wheel

def make (s : List Nat) : Strip := s.map (fun a => (a%3,a/3))

/-- A small alternative representative of any history, including the empty one. -/
def short (c : Nat) : Strip :=
  make (match c with
    | 0 => [8]
    | 1 => [0,0]
    | 2 => [0,3]
    | 3 => [3,0]
    | 4 => [0]
    | 5 => [1,3]
    | 6 => [0,2]
    | 7 => [1]
    | 8 => [0,4]
    | 9 => [3]
    | 10 => [0,6]
    | 11 => []
    | 12 => [2]
    | 13 => [4]
    | 14 => [6]
    | _ => [5])

theorem builds (c : Nat) (h : c<16) : key (short c)=c ∧ (short c).length≤2 := by
  have z : ∀ i : Fin 16, key (short i)=i.val ∧ (short i).length≤2 := by decide
  exact z ⟨c,h⟩

theorem tiny (s : Strip) :
    (short (key s)).length≤2 ∧ same (short (key s)) s :=
  ⟨(builds _ (fits_four _)).2,faithful (builds _ (fits_four _)).1⟩

def after (a b : Nat) := key (short a++short b)

theorem packed_join (u v : Strip) : after (key u) (key v)=key (u++v) :=
  concatenated (builds _ (fits_four u)).1 (builds _ (fits_four v)).1

theorem after_assoc {a b c : Nat} (h : a<16) (l : b<16) (r : c<16) :
    after (after a b) c=after a (after b c) := by
  have solve (u v w : Strip) :
      after (after (key u) (key v)) (key w)=after (key u) (after (key v) (key w)) := by
    simp only [packed_join,List.append_assoc]
  simpa only [(builds _ h).1,(builds _ l).1,(builds _ r).1] using
    solve (short a) (short b) (short c)

def pin (i j : Nat) : Strip :=
  make (match i,j with
    | 0,0 => [1,3]
    | 0,1 => [1,2]
    | 0,_ => [1,5]
    | 1,0 => [0,3]
    | 1,1 => [0,2]
    | 1,_ => [0,5]
    | _,0 => [0,0]
    | _,1 => [3,0]
    | _,_ => [0,4])

theorem pin_size (i j : Nat) : (pin i j).length=2 := by
  unfold pin
  split <;> rfl

theorem unit {i j k : Nat} (hi : i≤2) (hj : j≤2) (hk : k≤2) :
    flow (pin i j) k=if k=i then some j else none := by
  have law : ∀ a b c : Fin 3, flow (pin a b) c=if c.val=a.val then some b.val else none := by
    decide
  exact law ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩

end Xinghan.Marked.Cut
