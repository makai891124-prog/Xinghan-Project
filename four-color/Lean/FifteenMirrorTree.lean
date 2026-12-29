import FifteenMirrorAsk

/-!
每次可根据此前回答更换续段。五问树达到二叉树的下界。为免依赖具体枚举过程，成本下界适用于任意二叉树。
-/
namespace Xinghan.Marked.Mirror

open Q

variable {i j k x y t : P} {s r u v w : List P}

inductive Tree where
  | leaf (d : Mark)
  | ask (q : Mark) (yes no : Tree)

open Tree

def reply : Tree → Mark → Mark
  | .leaf e, _ => e
  | .ask q u v, d => if query d q then reply u d else reply v d

def depth : Tree → Nat
  | .leaf _ => 0
  | .ask _ u v => (max (depth u) (depth v))+1

def leaves : Tree → List Mark
  | .leaf d => [d]
  | .ask _ u v => leaves u ++ leaves v

theorem exists_leaf (T : Tree) (d : Mark) : reply T d ∈ leaves T := by
  induction T with
  | leaf _ => exact List.mem_cons_self
  | ask _ u v a b =>
    rw [leaves,List.mem_append,reply]
    split
    · exact .inl a
    exact .inr b

theorem leaves_le (T : Tree) : (leaves T).length≤2^depth T := by
  induction T with
  | leaf _ => exact Nat.le_refl 1
  | ask q u v a b =>
    rw [leaves,List.length_append,depth,Nat.pow_succ]
    have t : 2^depth u ≤ 2^max (depth u) (depth v) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have k : 2^depth v ≤ 2^max (depth u) (depth v) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    omega

def solves (T : Tree) := ∀ d, reply T d=d

theorem at_least_five (T : Tree) (h : solves T) : 5≤depth T := by
  have e : List.range 17 ⊆ (leaves T).map rank := by
    intro n p
    have f := exists_leaf T (decode n)
    rw [h] at f
    exact List.mem_map.mpr ⟨_,f,rank_decode (List.mem_range.mp p)⟩
  have u := List.nodup_range.length_le_of_subset e
  rw [List.length_range,List.length_map] at u
  by_cases k : 5≤depth T
  · exact k
  have f : 2^depth T≤2^4 := Nat.pow_le_pow_right (by decide) (by omega)
  have := leaves_le T
  omega

/-- Test the two directed paths for one unordered pair. -/
def arrows (i : P) : Tree :=
  let x := i+.a
  let y := i+.b
  let q := Mark.one x y
  let r := Mark.one y x
  .ask q (.ask r (.leaf (.two i true)) (.leaf r)) (.ask r (.leaf q) (.leaf .void))

def diagonal : Tree :=
  .ask (.one .z .z)
    (.ask (.one .a .a)
      (.ask (.one .b .b) (.leaf .unit) (.leaf (.two .b false)))
      (.ask (.one .b .b) (.leaf (.two .a false)) (.leaf (.one .z .z))))
    (.ask (.one .a .a)
      (.ask (.one .b .b) (.leaf (.two .z false)) (.leaf (.one .a .a)))
      (.leaf (.one .b .b)))

def five : Tree :=
  .ask (.two .z true) (arrows .z)
    (.ask .unit diagonal (.ask (.two .a true) (arrows .a) (arrows .b)))

theorem five_ok : solves five := by
  intro d
  cases d with
  | unit | void => rfl
  | two i p => cases i <;> cases p <;> rfl
  | one i j => cases i <;> cases j <;> rfl

theorem minimum : solves five ∧ depth five=5 ∧ ∀ T, solves T → depth five≤depth T :=
  ⟨five_ok,rfl,at_least_five⟩

end Xinghan.Marked.Mirror
